module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Shift
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Wide
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! The scale of the shift embedding and the iterated-logarithm lower bounds. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Scale

variable {k r t b m l : ℕ} {A Y : Type}

open Filter Real
variable {M : ℕ}

def L2 := Real.logb 2
def L4 (x : ℝ) := L2 (L2 (L2 (L2 x)))

theorem log_pow_nat {a y : ℕ} {x : ℝ} (ha : 1 < a) (hx : 0 < x) (h : x ≤ ↑(a^y)) :
    logb a x ≤ y := by
  have h' : 1 < (a:ℝ) := by exact_mod_cast ha
  rw [logb_le_iff_le_rpow h' hx,rpow_natCast]
  simpa using h

theorem L2_le {x : ℝ} {y : ℕ} (hx : 0 < x) (h : x ≤ ↑(2^y:ℕ)) :
    L2 x ≤ y := by
  simpa [L2] using log_pow_nat (a := 2) (by decide) hx h

theorem L2_gt {x : ℝ} {y : ℕ} (h : (2:ℝ)^y < x) : (y:ℝ) < L2 x := by
  have hx : 0 < x := lt_trans (by positivity) h
  rw [L2,lt_logb_iff_rpow_lt (by norm_num) hx,rpow_natCast]
  exact h

theorem shift_log (hM : 5 ≤ M) :
    max (1:ℝ) (L4 M) ≤ shiftChi 5 M := by
  have hm : (4:ℝ) < M := by exact_mod_cast hM
  have h1 : (2:ℝ) < L2 M := by simpa using L2_gt (x := M) (y := 2) (by norm_num; exact hM)
  have h2 : (1:ℝ) < L2 (L2 M) := by simpa using L2_gt (x := L2 M) (y := 1) (by simpa using h1)
  have h3 : 0 < L2 (L2 (L2 M)) := logb_pos (by norm_num) h2
  have H := shift_five M
  have hp : 1 ≤ shiftChi 5 M := by
    by_contra hn
    let v : Tup 5 M := ⟨Fin.castLE hM,fun _ _ e => e⟩
    obtain ⟨c,_⟩ := chrom_attain (R := @Shift 5 M) (shift_irrefl (by decide))
    have : (c v).val < shiftChi 5 M := (c v).isLt
    omega
  refine max_le (by exact_mod_cast hp) ?_
  exact L2_le h3 (L2_le (by linarith : 0 < L2 (L2 M))
    (L2_le (by linarith : 0 < L2 M) (L2_le (by linarith : 0 < (M:ℝ)) (by exact_mod_cast H))))

variable [Fintype A] [Nontrivial A]

theorem narrow_bounds (hb : 1 ≤ b) (ht : b ≤ t)
    (hM : 5 ≤ M) (hk : t*M.choose 3+(b-1) ≤ k) (hl : 4 ≤ l) :
    max (1:ℝ) (L4 M) ≤ shiftChi 5 M ∧ shiftChi 5 M ≤ X A k b t l ∧
    ⌈logb (Fintype.card A) (shiftChi 5 M)⌉₊ ≤ R A k b t l := by
  have H := narrow_finite (A := A) hb ht hM hk hl
  have hp := (le_max_left _ _).trans (shift_log hM)
  exact ⟨shift_log hM,H.1,Nat.ceil_le.mpr
    (log_pow_nat Fintype.one_lt_card (by linarith) (by exact_mod_cast H.2))⟩

/-- Largest integer whose cube fits the sufficient cubic approximation. -/
def scale (b t k : ℕ) := ⌊(6*((k:ℝ)-b+1)/t) ^ (3:ℝ)⁻¹⌋₊

theorem scale_iff (hb : b ≤ k) (ht : 1 ≤ t) : M ≤ scale b t k ↔
    t*M^3+b ≤ 6*k+6 - 5*b := by
  have hb' : (b:ℝ) ≤ k := by exact_mod_cast hb
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hx : 0 ≤ 6*((k:ℝ)-b+1)/t := div_nonneg (by linarith) ht'.le
  rw [scale,Nat.le_floor_iff (by positivity),le_rpow_inv_iff_of_pos (by positivity) hx (by norm_num),
    show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast,le_div_iff₀ ht']
  have h : (M:ℝ)^3 * t ≤ 6*((k:ℝ)-b+1) ↔ (t:ℝ)*M^3+6*b ≤ 6*k+6 := by
    constructor <;> intro h <;> linarith
  rw [h]
  have hh : (t:ℝ)*M^3+6*b ≤ 6*k+6 ↔ t*M^3+6*b ≤ 6*k+6 := by norm_cast
  rw [hh]; omega

theorem scale_fit (hb0 : 1 ≤ b) (hb : b ≤ k) (ht : 1 ≤ t) :
    t*(scale b t k).choose 3+(b-1) ≤ k := by
  let M := scale b t k
  have h := (scale_iff (M := M) hb ht).mp le_rfl
  have hh : M.choose 3*6 ≤ M^3 := by
    have H := Nat.choose_le_pow_div (α := ℝ) 3 M
    norm_num [Nat.factorial] at H
    exact_mod_cast (show (M.choose 3 : ℝ) * 6 ≤ (M:ℝ)^3 by linarith)
  have H := Nat.mul_le_mul_left t hh
  rw [← mul_assoc] at H
  change t*M.choose 3+(b-1) ≤ k
  omega

theorem scale_lim (b : ℕ) (ht : 1 ≤ t) : Tendsto (scale b t) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (t*m^3+6*b)] with k hk
  exact (scale_iff (by omega : b ≤ k) ht).mpr (by omega)

theorem narrow_lim (hb : 1 ≤ b) (ht : b ≤ t) (hl : 4 ≤ l) :
    Tendsto (fun k => X A k b t l) atTop atTop ∧
    Tendsto (fun k => R A k b t l) atTop atTop := by
  have aux (m : ℕ) : ∀ᶠ k in atTop, m < X A k b t l ∧ m < Fintype.card A ^ R A k b t l := by
    let M := 5 + 2 ^ (2 ^ (2 ^ (2 ^ m)))
    filter_upwards [eventually_ge_atTop (t*M.choose 3+(b-1))] with k hk
    have h := narrow_finite (A := A) hb ht (show 5 ≤ M from Nat.le_add_right _ _) hk hl
    have h' : m < shiftChi 5 M := by
      by_contra hn
      have H : Monotone fun x : ℕ => 2^x := fun _ _ e => Nat.pow_le_pow_right (by decide) e
      have := (shift_five M).trans (H (H (H (H (le_of_not_gt hn)))))
      unfold M at this
      exact (Nat.not_succ_le_self _ (le_trans (Nat.succ_le_of_lt (Nat.lt_add_of_pos_left (by decide : 0 < 5))) this))
    exact ⟨h'.trans_le h.1,h'.trans_le h.2⟩
  constructor
  · exact tendsto_atTop.2 fun m => (aux m).mono fun _ h => h.1.le
  · refine tendsto_atTop.2 fun m => ?_
    filter_upwards [aux (Fintype.card A ^ m)] with k h
    by_contra hn
    exact h.2.not_ge (Nat.pow_le_pow_right Fintype.card_pos (le_of_not_ge hn))

end Scale

section Growth

variable {k r t b m l : ℕ} {A Y : Type}

open Filter Real

theorem scale_power (hk : b ≤ k) (ht : 1 ≤ t) (hb : b ≤ t)
    (h1 : t ≤ scale b t k) (h2 : 3 ≤ scale b t k) :
    k ≤ (scale b t k)^5 := by
  let M := scale b t k
  have h : ¬(t*(M+1)^3+b ≤ 6*k+6 - 5*b) :=
    fun h => (Nat.not_succ_le_self M) ((scale_iff hk ht).mpr h)
  have h3 : M + 1 ≤ 2*M := by unfold M; omega
  have h4 : t*(M+1)^3 ≤ M*(2*M)^3 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h3 3)
  have h5 : M*(2*M)^3 = 8*M^4 := by ring
  have h6 : M ≤ M^4 := Nat.le_self_pow (by decide) _
  have h7 : 3*M^4 ≤ M^5 := by
    rw [pow_succ]; exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ h2)
  change t ≤ M at h1
  change k ≤ M^5
  omega

theorem log_step {u v : ℕ → ℝ} {c : ℕ} (hu : Tendsto u atTop atTop)
    (hv : Tendsto v atTop atTop) (H : ∀ᶠ k in atTop, u k ≤ (v k)^c) :
    (∀ᶠ k : ℕ in atTop, L2 (u k) ≤ (c:ℝ)*L2 (v k)) ∧
    (∀ᶠ k : ℕ in atTop, L2 (u k) ≤ (L2 (v k))^2) := by
  have h : ∀ᶠ k : ℕ in atTop, L2 (u k) ≤ (c:ℝ)*L2 (v k) := by
    filter_upwards [hu.eventually (eventually_gt_atTop 0),H] with k hk h
    unfold L2
    rw [← logb_pow]
    exact logb_le_logb_of_le (by norm_num) hk h
  refine ⟨h,?_⟩
  have H' : Tendsto (fun k => L2 (v k)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp hv
  filter_upwards [H'.eventually (eventually_ge_atTop (c:ℝ)),h] with k hk h
  rw [sq]
  exact h.trans (mul_le_mul_of_nonneg_right hk ((Nat.cast_nonneg _).trans hk))

theorem scale_log (hb : b ≤ t) (ht : 1 ≤ t) :
    (∀ᶠ k : ℕ in atTop, L4 k ≤ 2*L4 (scale b t k)) ∧
    (∀ᶠ k : ℕ in atTop, L2 (L4 k) ≤ 2*L2 (L4 (scale b t k))) := by
  have H := scale_lim b ht
  have h1 : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k => (scale b t k:ℝ)) atTop atTop := h1.comp H
  have H0 : ∀ᶠ k : ℕ in atTop, (k:ℝ) ≤ (scale b t k:ℝ)^5 := by
    filter_upwards [eventually_ge_atTop b,H.eventually (eventually_ge_atTop t),
      H.eventually (eventually_ge_atTop 3)] with k hk ha ha'
    exact_mod_cast scale_power hk ht hb ha ha'
  have p : Tendsto L2 atTop atTop := tendsto_logb_atTop (by norm_num)
  have H1 := (log_step h1 h2 H0).2
  have H2 := (log_step (p.comp h1) (p.comp h2) H1).2
  have H3 := (log_step (p.comp (p.comp h1)) (p.comp (p.comp h2)) H2).2
  have H4 := log_step (p.comp (p.comp (p.comp h1))) (p.comp (p.comp (p.comp h2))) H3
  have H5 := log_step (p.comp (p.comp (p.comp (p.comp h1))))
    (p.comp (p.comp (p.comp (p.comp h2)))) H4.2
  norm_num at H4 H5 ⊢
  exact ⟨H4.1,H5.1⟩

variable [Fintype A] [Nontrivial A]

theorem narrow_growth (hb : 1 ≤ b) (ht : b ≤ t) (hl : 4 ≤ l) :
    ∀ᶠ k : ℕ in atTop, L4 k ≤ 2 * X A k b t l ∧
      L2 (L4 k) ≤ 2 * L2 (Fintype.card A) * R A k b t l := by
  have h := hb.trans ht
  have p : Tendsto L2 atTop atTop := tendsto_logb_atTop (by norm_num)
  have p' : Tendsto (fun k => L4 (scale b t k)) atTop atTop :=
    p.comp (p.comp (p.comp (p.comp (tendsto_natCast_atTop_atTop.comp (scale_lim b h)))))
  filter_upwards [(scale_log ht h).1,(scale_log ht h).2,
    (scale_lim b h).eventually (eventually_ge_atTop 5),eventually_ge_atTop b,
    p'.eventually (eventually_gt_atTop 0)] with k ha ha' hm hk hp
  have H := narrow_finite (A := A) hb ht hm (scale_fit hb hk h) hl
  have H' := (le_max_right _ _).trans (shift_log hm)
  have h1 : L4 (scale b t k) ≤ X A k b t l := H'.trans (by exact_mod_cast H.1)
  have h2 : L4 (scale b t k) ≤ (Fintype.card A : ℝ)^R A k b t l :=
    H'.trans (by exact_mod_cast H.2)
  have h3 := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp h2
  rw [logb_pow] at h3
  unfold L2 at ha' ⊢
  constructor <;> linarith

theorem narrow_exceeds (hb : 1 ≤ b) (ht : b ≤ t) (hl : 4 ≤ l) :
    ∀ᶠ k in atTop, N A l b (2*t) < R A k b t l :=
  (narrow_lim (A := A) hb ht hl).2.eventually (eventually_gt_atTop _)

theorem wide_eventual [CommRing A] (hb : t < b) (ht : b ≤ 2*t) (hl : 2 ≤ l) :
    ∀ᶠ k in atTop, R A k b t l = 2*t+1-b := by
  filter_upwards [eventually_ge_atTop b] with k h
  exact (wide_exact hb ht h hl).1

theorem threshold_drop [CommRing A] (ht : 1 ≤ t) (hl : 4 ≤ l) :
    Tendsto (fun k => R A k t t l - R A k (t+1) t l) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [wide_eventual (A := A) (by omega : t < t+1) (by omega) (by omega : 2 ≤ l),
    (narrow_lim (A := A) ht le_rfl hl).2.eventually (eventually_ge_atTop (m+t))] with k hk h
  omega

theorem iterated_positive {M : ℕ} (hm : 16 < M) : 0 < L4 M ∧
    (2^16 < M → 0 < logb (Fintype.card A) (L4 M)) := by
  have hb : 1 < (2:ℝ) := by norm_num
  have h1 : (4:ℝ) < L2 M := by
    simpa using L2_gt (x := M) (y := 4) (by norm_num; exact hm)
  have h2 : (2:ℝ) < L2 (L2 M) := by
    simpa using L2_gt (x := L2 M) (y := 2) (by norm_num; exact h1)
  have h3 : (1:ℝ) < L2 (L2 (L2 M)) := by
    simpa using L2_gt (x := L2 (L2 M)) (y := 1) (by simpa using h2)
  refine ⟨logb_pos hb h3,fun H => logb_pos (by exact_mod_cast (Fintype.one_lt_card (α := A))) ?_⟩
  have g1 : (16:ℝ) < L2 M := by
    simpa using L2_gt (x := M) (y := 16) (by exact_mod_cast H)
  have g2 : (4:ℝ) < L2 (L2 M) := by
    simpa using L2_gt (x := L2 M) (y := 4) (by norm_num; exact g1)
  have g3 : (2:ℝ) < L2 (L2 (L2 M)) := by
    simpa using L2_gt (x := L2 (L2 M)) (y := 2) (by norm_num; exact g2)
  simpa [L4] using L2_gt (x := L2 (L2 (L2 M))) (y := 1) (by simpa using g3)

theorem iterated_lower {M : ℕ} (hb : 1 ≤ b) (ht : b ≤ t) (hm : 16 < M)
    (hk : t*M.choose 3+(b-1) ≤ k) (hl : 4 ≤ l) :
    logb (Fintype.card A) (L4 M) ≤ R A k b t l := by
  have h₀ := (le_max_right _ _).trans (shift_log (by omega : 5 ≤ M))
  have h₁ := (narrow_finite (A := A) hb ht (by omega : 5 ≤ M) hk hl).2
  exact log_pow_nat Fintype.one_lt_card (iterated_positive (A := A) hm).1
    (h₀.trans (by exact_mod_cast h₁))

end Growth

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
