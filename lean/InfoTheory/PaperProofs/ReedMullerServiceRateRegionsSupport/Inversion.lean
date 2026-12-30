module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Peaks
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Systematic–monomial comparisons in codimension two

A two-price certificate suffices for the strict ratio comparison, without
the exact optimum. Give the origin price 1/3 and all other points 1/N.
A standard recovery contains the origin. Any other recovery has enough
points to pay the intercept reciprocal even at the smaller price.
-/

@[expose] public section
open Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

theorem object_count (r m : ℕ) :
    Fintype.card (Object r m) = ∑ i ∈ range (r+1), m.choose i := by
  have h := card_small (univ : Cube m) r
  rw [card_univ,Fintype.card_fin] at h
  rw [← h, small, powerset_univ]
  exact Fintype.card_subtype _

theorem codim_count (hm : 2 ≤ m) : Fintype.card (Object (m-2) m) = 2^m - m - 1 := by
  let g : Object (m-2) m ≃ {J : Cube m // ¬J.card ≤ 1} :=
    { toFun := fun J => ⟨J.valᶜ, by
        rw [card_compl,Fintype.card_fin]
        have := J.property
        omega⟩
      invFun := fun J => ⟨J.valᶜ, by
        rw [card_compl,Fintype.card_fin]
        have := J.property
        omega⟩
      left_inv := fun J => Subtype.ext (compl_compl _)
      right_inv := fun J => Subtype.ext (compl_compl _) }
  rw [Fintype.card_congr g,Fintype.card_subtype_compl,Fintype.card_finset,Fintype.card_fin]
  change 2^m - Fintype.card (Object 1 m) = _
  rw [object_count]
  simp [sum_range_succ]
  omega

theorem systematic_dimension {I : Type} [Fintype I] [DecidableEq I]
    {G : I → Cube m → ZMod 2} {s : I ↪ Cube m} (hs : Systematic G s) (hg : Generates r G) :
    Fintype.card I = Fintype.card (Object r m) := by
  have hi : Function.Injective (Word G) := by
    intro u v h
    funext i
    simpa [Word,hs i,mul_ite] using congrFun h (s i)
  have hj : Function.Injective (Word (monomial r m)) := by
    intro u v h
    have coeff (w : Object r m → ZMod 2) (J : Object r m) :
        anf (Word (monomial r m) w) J.val = w J := by
      unfold anf Word
      rw [sum_comm]
      have hrec := standard_recovery J
      unfold Recover at hrec
      simp_rw [← mul_sum,hrec]
      simp [mul_ite]
    funext J
    rw [← coeff u J,h,coeff]
  have he : Set.range (Word G) = Set.range (Word (monomial r m)) := by
    ext c
    exact (hg c).symm.trans (degree_iff c)
  have hh := congrArg Set.ncard he
  rw [Set.ncard_range_of_injective hi,Set.ncard_range_of_injective hj] at hh
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card] at hh
  exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hh

theorem intercept_strict (hr : r+2 ≤ m) {l : ℕ} (hl : l ≤ r) (hpos : 0 < l) :
    intercept r m 0 < intercept r m l := by
  have h1 : (1 : ℝ) < 2 ^ l := one_lt_pow₀ (by norm_num) hpos.ne'
  have h2 : (2 : ℝ) ^ (r+1) < 2 ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
  unfold intercept
  rw [add_lt_add_iff_left,div_lt_div_iff₀ (pow_step (Nat.zero_le _)) (pow_step hl),pow_zero]
  linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

theorem intercept_three (hm : m = r + 2) {l : ℕ} (hl : l ≤ r) :
    3 < intercept r m l := by
  have he : (2 : ℝ)^m = 2^(r+1) * 2 := by rw [hm,pow_succ _ (r+1)]
  unfold intercept
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (pow_step hl),he]
  linarith [show (0 : ℝ) < 2^l by positivity]

theorem intercept_distance (hm : m = r + 2) {l : ℕ} (hl : l ≤ r) :
    (1 : ℝ) / intercept r m l ≤ (2 ^ (r+1) - 2 ^ l) / 2 ^ m := by
  have h := pow_step hl
  have h1 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl
  rw [div_le_div_iff₀ (intercept_pos (by omega) hl) (by positivity)]
  unfold intercept
  rw [mul_add,mul_one,mul_div_cancel₀ _ h.ne',pow_succ]
  linarith

theorem codim_ratio_bound (hm : m = r+2) {a : Object r m → ℝ}
    (ha : Serves (monomial r m) (fun _ => 1) a) :
    ∑ I, a I / intercept r m I.val.card < 4 / 3 := by
  let w (x : Cube m) : ℝ := 1 / 2^m + if x = ∅ then 1/3 - 1/2^m else 0
  have hp : (0 : ℝ) < 2^m := by positivity
  have h3 : (3 : ℝ) ≤ 2^m := by
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ m by omega)
    norm_num at hh
    linarith
  have h0 : 0 ≤ (1 : ℝ) / 3 - 1 / 2^m := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num) h3)
  have hmin (x) : 1 / 2^m ≤ w x := le_add_of_nonneg_right (by split <;> first | exact h0 | exact le_rfl)
  have hw (x) := (one_div_pos.mpr hp).le.trans (hmin x)
  have hdual : Dual (monomial r m) w (fun I => 1 / intercept r m I.val.card) := by
    intro I R hR
    by_cases he : R = I.val.powerset
    · subst R
      have hh := single_le_sum (f := w) (fun x _ => hw x) (mem_powerset.mpr (empty_subset I.val))
      have hw0 : w ∅ = 1/3 := by simp [w]
      rw [hw0] at hh
      exact (one_div_le_one_div_of_le (by norm_num) (intercept_three hm I.property).le).trans hh
    · have hcard : (2 : ℝ)^(r+1) ≤ R.card + (2 : ℝ)^I.val.card := by
        exact_mod_cast nonstandard_size (by omega) hR he
      refine (intercept_distance hm I.property).trans (le_trans ?_
        (sum_le_sum (s := R) (fun x _ => hmin x)))
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hh := hdual.bound hw ha
  simp only [w, one_div, inv_mul_eq_div, mul_one, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    sum_ite_eq',mem_univ,↓reduceIte,mul_inv_cancel₀ hp.ne'] at hh
  linarith [inv_pos.mpr hp]

theorem uniform_weighted (hr : r < m) {a : Object r m → ℝ}
    (ha : Serves (monomial r m) (fun _ => 1) a) :
    ∑ I, (2 ^ (r+1) - (2 : ℝ)^I.val.card) * a I ≤ 2^m + 2^(r+1) - 2 := by
  let b : ℝ := 2 ^ (r+1) - 2
  have hb : 0 ≤ b := sub_nonneg.mpr (le_self_pow₀ (by norm_num) (by omega))
  have hd : Dual (monomial r m) (fun x => 1 + if x = ∅ then b else 0)
      (fun I => 2 ^ (r+1) - (2 : ℝ)^I.val.card) := by
    intro I R hR
    apply distance_price hr hR _ hb
    unfold b
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := I.val.card)]
  have hh := hd.bound (fun x => add_nonneg zero_le_one
    (by split <;> first | exact hb | exact le_rfl)) ha
  simpa [sum_add_distrib,b,← add_sub_assoc] using hh

theorem codim_total_bound (hm : m = r+2) {a : Object r m → ℝ}
    (ha : Serves (monomial r m) (fun _ => 1) a) : ∑ I, a I < 5 := by
  -- At codimension two, the uniform distance certificate by itself
  -- charges the origin too much. Price the aggregate directly instead.
  let w (x : Cube m) : ℝ := 1 + if x = ∅ then 2^r - 1 else 0
  have hb : (0 : ℝ) ≤ 2 ^ r - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hw (x) : 1 ≤ w x :=
    le_add_of_nonneg_right (by split <;> first | exact hb | exact le_rfl)
  have hpos (x) := zero_le_one.trans (hw x)
  have hd : Dual (monomial r m) w (fun _ => 2^r) := by
    intro I R hR
    by_cases he : R = I.val.powerset
    · subst R
      have hle := single_le_sum (f := w) (fun x _ => hpos x)
        (mem_powerset.mpr (empty_subset I.val))
      simpa [w] using hle
    · have hc : (2 : ℝ)^(r+1) ≤ R.card + (2 : ℝ)^I.val.card := by
        exact_mod_cast nonstandard_size (by omega) hR he
      rw [pow_succ] at hc
      refine le_trans ?_ (sum_le_sum (s := R) (fun x _ => hw x))
      rw [sum_const,nsmul_eq_mul,mul_one]
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) I.property]
  have hh' := hd.bound hpos ha
  simp only [w,mul_one,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,
    Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,sum_ite_eq',mem_univ,
    ↓reduceIte] at hh'
  have he : (2 : ℝ)^m = 2^r * 4 := by rw [hm,pow_add]; norm_num
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℝ)^r by positivity)
  linarith

theorem codim_sym_bound (hm : m = r+2) {z : ℝ}
    (hz : z ∈ Symmetric (monomial r m) (fun _ => 1)) :
    z ≤ 5 / (2^m - (m : ℝ) - 1) := by
  have hk := codim_count (show 2 ≤ m by omega)
  rw [show m-2 = r by omega] at hk
  have hi : Nonempty (Object r m) := ⟨⟨∅, by simp⟩⟩
  have hcard : 0 < Fintype.card (Object r m) := Fintype.card_pos
  have he : (Fintype.card (Object r m) : ℝ) = 2^m - (m : ℝ) - 1 := by
    rw [hk,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one]
  rw [← he,le_div_iff₀ (Nat.cast_pos.mpr hcard),mul_comm]
  simpa using (codim_total_bound hm (a := fun _ => z) hz).le

theorem ratio_asymptotic :
    Tendsto (fun m : ℕ => ((2^m - (m : ℝ) - 1) / intercept (m-2) m 0) / (2^m / 3))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) / 2^m) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / 2^m) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have he : Tendsto (fun m : ℕ => intercept (m-2) m 0) atTop (𝓝 3) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
    have hh := h.add ((h.sub h0).div ((tendsto_const_nhds (x := (1 : ℝ)/2)).sub h0)
      (by norm_num))
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hh' : (2 : ℝ)^(m-2+1) = 2^m / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),← pow_succ,show m-2+1+1 = m by omega]
    simp only [intercept,pow_zero,hh']
    congr 1
    have hp : (2 : ℝ)^m ≠ 0 := by positivity
    rw [← div_div_div_cancel_right₀ hp ((2 : ℝ)^m - 1) (2^m/2-1),
      sub_div ((2 : ℝ)^m) 1,div_self hp,sub_div ((2 : ℝ)^m/2) 1,
      div_right_comm ((2 : ℝ)^m) 2,div_self hp,one_div (2^m : ℝ)]
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h0).mul_const 3
  have hh := h.div he (by norm_num)
  norm_num at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev]
  have hc : (2 : ℝ)^m * ((2 : ℝ)^m)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (norm := ring) -3 * (intercept (m-2) m 0)⁻¹ * hc


theorem symmetric_max {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    {G : I → X → ZMod 2} (hg : Recoverable G) (i : I) :
    ∃ t, IsGreatest (Symmetric G (fun _ => 1)) t := by
  let C := {a : I → ℝ | Serves G (fun _ => 1) a} ∩ {a | ∀ j, a j = a i}
  have hc : IsCompact C := by
    apply (compact_region hg _).inter_right
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_apply j) (continuous_apply i)
  have hn : C.Nonempty := ⟨0,⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ _ _ => rfl,
    fun _ => by simp,fun _ => by simp [Load]⟩,fun _ => rfl⟩
  obtain ⟨a,ha,h⟩ := hc.exists_isMaxOn hn (continuous_apply i).continuousOn
  refine ⟨a i,?_,fun t ht => h (show (fun _ => t) ∈ C from ⟨ht, fun _ => rfl⟩)⟩
  change Serves G _ _
  have he : a = fun _ => a i := funext ha.2
  exact (congrArg (fun b => Serves G (fun _ => 1) b) he).mp ha.1

theorem ratio_max {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    {G : I → X → ZMod 2} (hg : Recoverable G) (p : I → ℝ) :
    ∃ z, IsGreatest (Ratios G (fun _ => 1) p) z := by
  have hn : {a | Serves G (fun _ => 1) a}.Nonempty := ⟨0,fun _ _ => 0,fun _ _ => le_rfl,
    fun _ _ _ => rfl,fun _ => by simp,fun _ => by simp [Load]⟩
  obtain ⟨a,ha,h⟩ := (compact_region hg _).exists_isMaxOn hn
    (f := fun a => ∑ i, a i / p i) (by fun_prop)
  refine ⟨_,⟨a,ha,rfl⟩,?_⟩
  rintro z ⟨b,hb,rfl⟩
  exact h hb

theorem basis_b_monomial (hm : m = r+2) :
    (∃ A, IsGreatest (Totals (monomial r m) (fun _ => 1)) A ∧ A < 5) ∧
    (∃ z, IsGreatest (Symmetric (monomial r m) (fun _ => 1)) z ∧
      z ≤ 5 / (2^m - (m : ℝ) - 1)) ∧
    (∃ ρ, IsGreatest (Ratios (monomial r m) (fun _ => 1)
      (fun I => intercept r m I.val.card)) ρ ∧ ρ < 4/3) ∧
    (∀ I : Object r m, 0 < I.val.card →
      IsGreatest (Peaks (monomial r m) (fun _ => 1) I) (intercept r m I.val.card) ∧
      intercept r m 0 < intercept r m I.val.card) := by
  have hg : Recoverable (monomial r m) := fun i => ⟨_, standard_recovery i⟩
  obtain ⟨A,hA⟩ := total_max hg (fun _ => zero_le_one)
  obtain ⟨z,hz⟩ := symmetric_max hg ⟨∅,by simp⟩
  obtain ⟨ρ,hρ⟩ := ratio_max hg (fun I => intercept r m I.val.card)
  refine ⟨⟨A,hA,?_⟩,⟨z,hz,codim_sym_bound hm hz.1⟩,⟨ρ,hρ,?_⟩,
    fun i hi => ⟨monomial_peak (by omega) i,intercept_strict hm.ge i.property hi⟩⟩
  · obtain ⟨a,ha,rfl⟩ := hA.1
    exact codim_total_bound hm ha
  · obtain ⟨a,ha,rfl⟩ := hρ.1
    exact codim_ratio_bound hm ha

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
