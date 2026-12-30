import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A rational logarithm by bounded integer search, and entropy continuity. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset Real

def logIndex (n : ℕ) (x : ℚ) : ℕ :=
  Nat.findGreatest (fun k => (2:ℚ)^k ≤ x^n) ⌈2 * x * n⌉₊

def approxLog (n : ℕ) (x : ℚ) : ℚ := logIndex n x / (n : ℚ)

def approxTerm (n : ℕ) (x : ℚ) : ℚ := x * approxLog n x⁻¹

private theorem log_two_lb : 1/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at h
  linarith

theorem approxLog_error {x : ℚ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n) :
    |(approxLog n x : ℝ) - log2 x| ≤ 1/(n : ℝ) := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have h2 : (0:ℝ) < log 2 := by linarith [log_two_lb]
  have hp : (0:ℝ) < x := by linarith
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have equiv (k : ℕ) : (2:ℚ)^k ≤ x^n ↔ (k:ℝ) ≤ log2 x * n := by
    have hh : (2:ℚ)^k ≤ x^n ↔ (2:ℝ)^k ≤ (x:ℝ)^n := by norm_cast
    rw [hh, ← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow,
      log2, div_mul_eq_mul_div, le_div_iff₀ h2, mul_comm (log x)]
  have lo : (logIndex n x : ℝ) ≤ log2 x * n := by
    apply (equiv _).1
    exact Nat.findGreatest_spec (P := fun k => (2:ℚ)^k ≤ x^n)
      (Nat.zero_le _) (by simpa using one_le_pow₀ hx (n := n))
  have cap : log2 x * n ≤ (⌈2 * x * n⌉₊ : ℝ) := by
    have hc := Nat.le_ceil (2 * x * n)
    refine le_trans (b := 2 * (x:ℝ) * n) (mul_le_mul_of_nonneg_right ?_ np.le)
      (by exact_mod_cast hc)
    rw [log2, div_le_iff₀ h2]
    nlinarith [log_le_sub_one_of_pos hp, log_two_lb]
  have hi : log2 x * n < (logIndex n x : ℝ) + 1 := by
    by_contra! he
    have hk : ((logIndex n x + 1 : ℕ) : ℝ) ≤ log2 x * n := by push_cast; exact he
    have hl : logIndex n x + 1 ≤ ⌈2 * x * n⌉₊ := by exact_mod_cast hk.trans cap
    exact Nat.not_succ_le_self _ (Nat.le_findGreatest hl ((equiv _).2 hk))
  unfold approxLog
  push_cast
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem approxTerm_error {x : ℚ} (hx : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    |(approxTerm n x : ℝ) - negPLogP x| ≤ 1/(n : ℝ) := by
  rcases hx.eq_or_lt with he | hp
  · subst x; simp [approxTerm, negPLogP]
  have hp' : (0:ℝ) < x := by exact_mod_cast hp
  have h1 : (x:ℝ) ≤ 1 := by exact_mod_cast hx1
  have h := approxLog_error (one_le_inv₀ hp |>.2 hx1) hn
  have he : negPLogP x = (x:ℝ) * log2 (↑(x⁻¹) : ℝ) := by
    simp [negPLogP, hp'.not_ge, log2, log_inv, neg_div]
  rw [approxTerm, Rat.cast_mul, he, ← mul_sub, abs_mul, abs_of_pos hp']
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h

private lemma ordered_entropy {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (ht : 0 < t) (hd : y-x ≤ t*t) :
    |negPLogP y - negPLogP x| ≤ 4*t := by
  have d := sub_nonneg.mpr hxy
  have h1 : y-x ≤ t := by
    rcases le_total t 1 with h|h
    · nlinarith
    linarith
  rcases (hx.trans hxy).eq_or_lt with e | yp
  · have : x = y := by linarith
    rw [this, sub_self, abs_zero]; positivity
  have h2 : 0 < log 2 := by linarith [log_two_lb]
  have b : -(y-x) * log y ≤ 2*t := by
    have aux := Real.log_le_sub_one_of_pos (div_pos ht yp)
    rw [Real.log_div ht.ne' yp.ne'] at aux
    have ht' := one_sub_inv_le_log_of_pos ht
    have eq : (y-x)*(t/y) ≤ t := by
      rw [← mul_div_assoc, div_le_iff₀ yp]; nlinarith
    have e1 : (y-x)*t⁻¹ ≤ t := by
      rw [← div_eq_mul_inv, div_le_iff₀ ht]; exact hd
    nlinarith [mul_le_mul_of_nonneg_left aux d, mul_le_mul_of_nonneg_left ht' d]
  have p : -(y-x) * log y ≥ 0 :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr d) (log_nonpos yp.le hy)
  have hl : 0 ≤ x * (log y - log x) ∧ x * (log y - log x) ≤ y - x := by
    rcases hx.eq_or_lt with e|xp
    · rw [← e]; simp [yp.le]
    have aux := Real.log_le_sub_one_of_pos (div_pos yp xp)
    rw [Real.log_div yp.ne' xp.ne'] at aux
    refine ⟨mul_nonneg hx (sub_nonneg.mpr (log_le_log xp hxy)), ?_⟩
    exact (mul_le_mul_of_nonneg_left aux hx).trans (by rw [mul_sub, mul_div_cancel₀ _ xp.ne']; linarith)
  have form (z : ℝ) (hz : 0 ≤ z) : negPLogP z = -z * log z / log 2 := by
    rcases hz.eq_or_lt with e | zp
    · simp [← e, negPLogP]
    simp [negPLogP, zp.not_ge, log2]; ring
  rw [form y yp.le, form x hx, ← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2, abs_le]
  constructor <;> nlinarith [log_two_lb]

theorem entropy_modulus {x y t : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < t) (hd : |x-y| ≤ t*t) :
    |negPLogP x - negPLogP y| ≤ 4*t := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hd
    exact ordered_entropy hx.1 h hy.2 ht hd
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
  exact ordered_entropy hy.1 h hx.2 ht hd

run_cmd do
  for result in #[``approxLog_error, ``approxTerm_error, ``entropy_modulus] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc


/-! A finite grid of conditional kernels. Every row receives its leftover mass
at the distinguished output. Overfull integer rows decode to a point mass. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset
variable {Z X U : Type} [Fintype U] [DecidableEq U] [Inhabited U] {m : ℕ}

def raw (a : U → Fin (m+1)) (u : U) : ℚ := (a u).val / (m:ℚ)

def decode (a : U → Fin (m+1)) (u : U) : ℚ :=
  if ∑ v, raw a v ≤ 1 then
    raw a u + if u = default then 1 - ∑ v, raw a v else 0
  else if u = default then 1 else 0

theorem decode_simplex (a : U → Fin (m+1)) :
    (fun u => (decode a u : ℝ)) ∈ stdSimplex ℝ U := by
  have hr (u : U) : 0 ≤ raw a u := by unfold raw; positivity
  constructor
  · intro u
    change 0 ≤ (decode a u : ℝ)
    norm_cast
    unfold decode
    split_ifs <;> linarith [hr u]
  change ∑ u, (decode a u : ℝ) = 1
  norm_cast
  by_cases h : ∑ v, raw a v ≤ 1
  · simp [decode, h, sum_add_distrib]
  simp [decode,h]

theorem grid_row (hm : 0 < m) (q : U → ℝ) (hq : q ∈ stdSimplex ℝ U) :
    ∃ a : U → Fin (m+1), ∀ u, |(decode a u : ℝ) - q u| ≤
      (Fintype.card U + 1 : ℝ) / m := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have q1 (u : U) : q u ≤ 1 := hq.2 ▸
    (single_le_sum (s := univ) (f := q) (fun i _ => hq.1 i) (mem_univ u))
  let a (u : U) : Fin (m+1) := ⟨⌊q u * m⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right (q1 u) mp.le))⟩
  have bounds (u : U) : (raw a u : ℝ) ≤ q u ∧ q u - ↑(raw a u) ≤ 1/(m:ℝ) := by
    simp only [raw, a, Rat.cast_div, Rat.cast_natCast]
    have l := Nat.floor_le (mul_nonneg (hq.1 u) mp.le)
    have h := Nat.lt_floor_add_one (q u * m)
    constructor
    · exact (div_le_iff₀ mp).mpr l
    field_simp
    linarith
  have hs : ∑ u, (raw a u : ℝ) ≤ 1 :=
    (sum_le_sum (fun u _ => (bounds u).1)).trans_eq hq.2
  have hs' : ∑ u, raw a u ≤ 1 := by exact_mod_cast hs
  have he := sum_le_sum (s := univ) (fun u _ => (bounds u).2)
  rw [sum_sub_distrib,hq.2,sum_const,card_univ,nsmul_eq_mul] at he
  refine ⟨a, fun u => ?_⟩
  have ha : (Fintype.card U + 1 : ℝ) / m =
      (Fintype.card U : ℝ) * (1 / (m:ℝ)) + 1 / m := by ring
  rw [decode, if_pos hs', ha, abs_le]
  have hp : (0:ℝ) ≤ (Fintype.card U : ℝ) * (1 / (m:ℝ)) := by positivity
  have hb := bounds u
  split <;> push_cast <;> constructor <;> linarith [show (0:ℝ) < 1/m by positivity]

abbrev Grid (Z X U : Type) (m : ℕ) := Z → X → U → Fin (m+1)

def gridKernel (a : Grid Z X U m) (z : Z) (x : X) : U → ℚ := decode (a z x)

noncomputable def liftKernel (K : Z → X → U → ℚ) (z : Z) (x : X) (u : U) : ℝ :=
  K z x u

theorem grid_valid (a : Grid Z X U m) : Valid (liftKernel (gridKernel a)) :=
  fun z x => decode_simplex (a z x)

theorem grid_covers (hm : 0 < m) (K : Z → X → U → ℝ) (hK : Valid K) :
    ∃ a : Grid Z X U m, ∀ z x u, |liftKernel (gridKernel a) z x u - K z x u| ≤
      (Fintype.card U + 1 : ℝ) / m := by
  choose a ha using fun z x => grid_row hm _ (hK z x)
  exact ⟨a,ha⟩

run_cmd do
  for result in #[``grid_valid, ``grid_covers] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc

