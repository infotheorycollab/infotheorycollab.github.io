module

public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Pairwise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Finset

structure FloatCount where
  mant : ℕ
  exp : ℕ

def FloatCount.value (x : FloatCount) := x.mant * 2^x.exp

def shift (p v : ℕ) := Nat.log 2 v + 1 - p
def roundDown (p v cut : ℕ) : FloatCount := ⟨v / 2^shift p v, cut + shift p v⟩

theorem round_mant (p v cut : ℕ) : (roundDown p v cut).mant < 2^p := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ shift p v)).mpr
  rw [← pow_add]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) v).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold shift; omega))

/-- No cumulative loss estimate is needed for shifts. Rounding down
preserves every power-of-two lower bound, however deep the subtree. -/
theorem round_preserve {p v cut u : ℕ} (hp : 0 < p) (hu : 2^u ≤ v * 2^cut) :
    2^u ≤ (roundDown p v cut).value := by
  have hv : v ≠ 0 := by
    intro he
    simp [he] at hu
  have hsh : shift p v ≤ Nat.log 2 v := by unfold shift; omega
  have hpow := Nat.pow_le_of_le_log hv hsh
  let d := cut + shift p v
  change 2^u ≤ (v / 2^shift p v) * 2^d
  by_cases h : u ≤ d
  · have hlo : 1 ≤ v / 2^shift p v := (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by simpa using hpow)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.le_mul_of_pos_left _ hlo)
  · have he : u = u - d + (shift p v + cut) := by unfold d at *; omega
    have hh : 2^(u-d) * 2^shift p v ≤ v := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^cut)
      rw [mul_assoc, ← pow_add, ← pow_add, ← he]
      exact hu
    have hk : 2^(u-d) ≤ v / 2^shift p v := (Nat.le_div_iff_mul_le (by positivity)).mpr hh
    calc
      2^u = 2^(u-d) * 2^d := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := Nat.mul_le_mul_right _ hk

/-- Rows are indexed by possible left weights. The right count at
index j is already evaluated at parent weight minus j. -/
structure Table where
  rows : Finset ℕ
  left : ℕ → FloatCount
  right : ℕ → FloatCount

namespace Table
variable (T : Table)
def exponent (i : ℕ) := (T.left i).exp + (T.right i).exp
def cut (q : ℕ) := T.rows.sup T.exponent - q
def kept (q : ℕ) := T.rows.filter fun i => T.cut q ≤ T.exponent i
def term (q i : ℕ) := (T.left i).mant * (T.right i).mant * 2^(T.exponent i - T.cut q)
def scaled (q : ℕ) := ∑ i ∈ T.kept q, T.term q i
def parent (p q : ℕ) := roundDown p (T.scaled q) (T.cut q)

theorem selected {q i : ℕ} (hi : i ∈ T.kept q) :
    (T.left i).value * (T.right i).value ≤ T.scaled q * 2^T.cut q := by
  have he := (mem_filter.mp hi).2
  calc
    _ = T.term q i * 2^T.cut q := by
      unfold FloatCount.value term
      rw [mul_assoc _ (2^_) (2^_), ← pow_add, Nat.sub_add_cancel he]
      unfold exponent
      rw [pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (single_le_sum (f := T.term q) (fun _ _ => Nat.zero_le _) hi)

def Fits (p n : ℕ) := T.rows.card ≤ n+1 ∧
  ∀ i ∈ T.rows, (T.left i).mant < 2^p ∧ (T.right i).mant < 2^p

theorem scaled_bound {p n : ℕ} (q : ℕ) (hf : T.Fits p n) :
    T.scaled q ≤ 2^(2*p + q + (Nat.clog 2 n + 1)) := by
  have hcard : (T.kept q).card ≤ 2^(Nat.clog 2 n + 1) := by
    have := Nat.le_pow_clog (by decide : 1 < 2) n
    have hpos : 0 < 2^(Nat.clog 2 n) := by positivity
    rw [pow_succ]
    exact (card_filter_le _ _).trans (hf.1.trans (by omega))
  have bound (i : ℕ) (hi : i ∈ T.kept q) : T.term q i ≤ 2^(2*p+q) := by
    have hr := (mem_filter.mp hi).1
    have he : T.exponent i ≤ T.rows.sup T.exponent := le_sup hr
    have hd : T.exponent i - T.cut q ≤ q := by unfold cut; omega
    obtain ⟨hl, hu⟩ := hf.2 i hr
    rw [pow_add, two_mul, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hl.le hu.le) (Nat.pow_le_pow_right (by decide) hd)
  apply (sum_le_sum bound).trans
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, pow_add _ _ (Nat.clog 2 n + 1), mul_comm]
  exact Nat.mul_le_mul_left _ hcard

theorem parent_bound {p n : ℕ} (q : ℕ) (hf : T.Fits p n) :
    (T.parent p q).exp + p ≤ T.cut q + (q + 2*p + Nat.clog 2 n + 2) := by
  have h := Nat.log_mono_right (b := 2) (T.scaled_bound q hf)
  rw [Nat.log_pow (by decide : 1 < 2)] at h
  unfold parent roundDown shift
  dsimp
  omega
end Table

/-- Right-to-left postorder of a selected split path at every vertex.
The left child receives the right exponent, the right child receives zero,
and the parent contributes the cut. No consistency assumptions on the
unselected rows beyond their bit budgets are needed. -/
inductive Trace (p q n : ℕ) : FloatCount → List ℕ → Prop where
  | frontier (m : ℕ) (hm : 0 < m) (hu : m < 2^p) : Trace p q n ⟨m,0⟩ [0]
  | join (T : Table) (hf : T.Fits p n) (i : ℕ) (hi : i ∈ T.kept q)
      {l r : List ℕ} (hl : Trace p q n (T.left i) l) (hr : Trace p q n (T.right i) r) :
      Trace p q n (T.parent p q) (r ++ l.map (· + (T.right i).exp) ++ [T.cut q])

def window (p q n : ℕ) := q + 2*p + Nat.clog 2 n + 2

variable {p q n : ℕ} {c : FloatCount} {xs : List ℕ}

theorem Trace.spec (hp : 0 < p) (H : Trace p q n c xs) :
    2^c.exp ≤ c.value ∧ c.mant < 2^p ∧ (∀ s ∈ xs, 2^s ≤ c.value) ∧
    xs.Pairwise (fun i j => i ≤ j + window p q n) := by
  induction H with
  | frontier m hm hu =>
    simp [FloatCount.value, show 1 ≤ m from hm, hu]
  | @join T hf i hi l r _ _ ihl ihr =>
    obtain ⟨hL, _, ls, lp⟩ := ihl
    obtain ⟨hR, mr, rs, rp⟩ := ihr
    have hLpos : 1 ≤ (T.left i).value := le_trans (by exact Nat.two_pow_pos _) hL
    have hRpos : 1 ≤ (T.right i).value := le_trans (by exact Nat.two_pow_pos _) hR
    have raw := T.selected hi
    have hraw : 0 < T.scaled q := Nat.pos_of_mul_pos_right
      ((Nat.mul_pos hLpos hRpos).trans_le raw)
    have hsh : shift p (T.scaled q) ≤ Nat.log 2 (T.scaled q) := by unfold shift; omega
    have hm : 1 ≤ (T.parent p q).mant := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^shift p (T.scaled q))).mpr
      simpa using Nat.pow_le_of_le_log hraw.ne' hsh
    have hv : 2^(T.parent p q).exp ≤ (T.parent p q).value := Nat.le_mul_of_pos_left _ hm
    have hm' : (T.parent p q).mant < 2^p := round_mant _ _ _
    have hh : ∀ s ∈ r ++ l.map (· + (T.right i).exp), 2^s ≤ (T.parent p q).value := by
      intro s hs
      apply round_preserve hp
      apply le_trans _ raw
      rcases List.mem_append.mp hs with hs|hs
      · exact (rs s hs).trans (Nat.le_mul_of_pos_left _ hLpos)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
        rw [pow_add]
        exact Nat.mul_le_mul (ls a ha) hR
    refine ⟨hv, hm', ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs|hs
      · exact hh s hs
      · obtain rfl := List.mem_singleton.mp hs
        exact (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show T.cut q ≤ (T.parent p q).exp from Nat.le_add_right _ _)).trans hv
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_map]
    refine ⟨⟨rp, lp.imp ?_, ?_⟩, by simp, ?_⟩
    · intro a b hab
      omega
    · intro a ha b hb
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
      have hsmall : 2^a < 2^(p + (T.right i).exp) := by
        rw [pow_add]
        exact (rs a ha).trans_lt (Nat.mul_lt_mul_of_pos_right mr (by positivity))
      have := lt_of_not_ge (fun h => hsmall.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h))
      unfold window
      omega
    · intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      have hsmall : 2^a < 2^(p + (T.parent p q).exp) := by
        rw [pow_add]
        exact (hh a ha).trans_lt (Nat.mul_lt_mul_of_pos_right hm' (by positivity))
      have := lt_of_not_ge (fun h => hsmall.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h))
      have := T.parent_bound q hf
      unfold window
      omega

theorem postorder (hp : 0 < p) (H : Trace p q n c xs)
    {i j : ℕ} (hij : i < j) (hj : j < xs.length) :
    xs[i] ≤ xs[j] + (q + 2*p + Nat.clog 2 n + 2) :=
  List.pairwise_iff_getElem.mp (H.spec hp).2.2.2 _ _ (by omega) hj hij

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Real Finset

variable {k n : ℕ} {α β : Type*}

theorem ratio_log {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    2*(v-u)/(v+u) ≤ log (v/u) := by
  let x := (v-u)/(v+u)
  have h : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hh : x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have he : (1+x)/(1-x) = v/u := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    have : 0 < v+u := by linarith
    field_simp
    ring
  have h₁ := sum_range_le_log_div h hh 1
  simp only [sum_range_one,mul_zero,zero_add,pow_one,he] at h₁
  rw [mul_div_assoc]
  change 2*x ≤ _
  linarith

theorem ratio_power {a b u v M L z : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 < u) (hv : u < v) (hh : b*v ≤ a*u)
    (hM : 0 < M) (hL : 0 < L) (h : 4*(v+u) ≤ M*L) (hz : M*z = v-u) :
    b * exp (8*z/L) ≤ a := by
  have hz' : 0 < z := pos_of_mul_pos_right (by linarith : 0 < M*z) hM.le
  have hl : 8*z/L ≤ 2*(v-u)/(v+u) := by
    rw [div_le_div_iff₀ hL (by linarith),← hz]
    linarith only [mul_le_mul_of_nonneg_right h hz'.le]
  have he : exp (8*z/L) ≤ v/u :=
    (exp_le_exp.mpr (hl.trans (ratio_log hu hv))).trans_eq (exp_log (div_pos (hu.trans hv) hu))
  refine (mul_le_mul_of_nonneg_left he hb).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hu]
  exact hh

def amount (l r i j : ℕ) : ℝ := (l.choose i:ℝ)*r.choose j
def offset (l r i j : ℕ) : ℝ := (i:ℝ) - l*(i+(j:ℝ))/(l+r)

theorem amount_bound (l r i j : ℕ) : amount l r i j ≤ (l+r).choose (i+j) := by
  unfold amount
  rw [Nat.add_choose_eq]
  exact_mod_cast (single_le_sum (f := fun ij : ℕ × ℕ => l.choose ij.1 * r.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl))

theorem offset_id {l r : ℕ} (hl : 0 < l) (i j : ℕ) :
    ((l:ℝ)+r)*offset l r i j = i*(r:ℝ)-l*j := by
  unfold offset
  field_simp
  ring

theorem step_ratio {l r i j : ℕ} (hl : 0 < l) (hi : i+1 ≤ l) (hj : j+1 ≤ r)
    {L : ℝ} (hL : 0 < L) (hs : 4*(l:ℝ)*r ≤ (l+r)*L)
    (hd : 0 < offset l r i (j+1)) :
    amount l r (i+1) j * exp (8*offset l r i (j+1)/L) ≤ amount l r i (j+1) := by
  let u := (l-i:ℕ)*((j+1:ℕ):ℝ)
  let v := (i:ℝ)*((r-(j+1):ℕ):ℝ)
  have h₁ : 0 < l-i := by omega
  have hu : 0 < u := by unfold u; positivity
  have h₂ : v-u = ((l:ℝ)+r)*offset l r i (j+1) := by
    rw [offset_id hl]
    unfold v u
    rw [Nat.cast_sub hj,Nat.cast_sub (by omega : i ≤ l)]
    push_cast
    ring
  have hv : u < v := sub_pos.mp (by rw [h₂];positivity)
  have h₃ : 4*(v+u) ≤ ((l:ℝ)+r)*L := by
    unfold v u
    rw [Nat.cast_sub hj,Nat.cast_sub (by omega : i ≤ l)]
    have hh : (i:ℝ) ≤ l := by exact_mod_cast (by omega : i ≤ l)
    have hh' : ((j+1:ℕ):ℝ) ≤ r := by exact_mod_cast hj
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hh'),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) (j+1))]
  refine ratio_power (by unfold amount;positivity) (by unfold amount;positivity) hu hv ?_
    (by positivity) hL h₃ h₂.symm
  have hx : v ≤ ((i+1:ℕ):ℝ)*((r-j:ℕ):ℝ) := by
    unfold v
    exact_mod_cast Nat.mul_le_mul (Nat.le_succ i) (show r-(j+1) ≤ r-j by omega)
  apply (mul_le_mul_of_nonneg_left hx (by unfold amount; positivity : 0 ≤ amount l r (i+1) j)).trans
  unfold amount u
  exact_mod_cast (show l.choose (i+1)*r.choose j*((i+1)*(r-j)) ≤
    l.choose i*r.choose (j+1)*((l-i)*(j+1)) by
    rw [mul_mul_mul_comm,Nat.choose_succ_right_eq,mul_mul_mul_comm (l.choose i) (r.choose (j+1)),
      Nat.choose_succ_right_eq])


theorem split_tail_right {l r : ℕ} (hl : 0 < l) {L : ℝ} (hL : 0 < L)
    (hsz : 4*(l:ℝ)*r ≤ (l+r)*L) (i j : ℕ) (hi : i ≤ l) (hj : j ≤ r) :
    amount l r i j * exp (4*(max (offset l r i j-1) 0)^2/L) ≤ (l+r).choose (i+j) := by
  induction i generalizing j with
  | zero =>
    have ho : offset l r 0 j ≤ 0 := by
      rw [offset,Nat.cast_zero,zero_sub]
      exact neg_nonpos.mpr (by positivity)
    simpa [max_eq_right (show offset l r 0 j-1 ≤ 0 by linarith)] using
      (show amount l r 0 j * exp 0 ≤ (l+r).choose (0+j) by simpa using amount_bound l r 0 j)
  | succ i ih =>
    by_cases h : offset l r (i+1) j - 1 ≤ 0
    · rw [max_eq_right h];simpa using amount_bound l r (i+1) j
    have he : offset l r (i+1) j - 1 = offset l r i (j+1) := by unfold offset;push_cast;ring
    have hp : 0 < offset l r i (j+1) := by linarith
    have h₀ : j+1 ≤ r := by
      by_contra! hn
      have hx' := offset_id (r := r) hl i (j+1)
      have h₁ : 0 < ((l:ℝ)+r)*offset l r i (j+1) := by positivity
      have h₂ : i*(r:ℝ) ≤ l*((j+1:ℕ):ℝ) := by
        exact_mod_cast Nat.mul_le_mul (show i ≤ l by omega) hn.le
      linarith
    have h₁ := ih (j+1) (by omega) h₀
    rw [max_eq_left (le_of_not_ge h),he,show i+1+j=i+(j+1) by omega]
    let x := offset l r i (j+1)
    have hs : x^2 ≤ 2*x+(max (x-1) 0)^2 := by
      rcases le_total (x-1) 0 with h'|h'
      · rw [max_eq_right h']; unfold x at *; nlinarith
      rw [max_eq_left h'];nlinarith
    have h₂ : 4*x^2/L ≤ 8*x/L+4*(max (x-1) 0)^2/L := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    apply le_trans _ h₁
    apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂)
      (by unfold amount;positivity : 0 ≤ amount l r (i+1) j))
    rw [exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (step_ratio hl hi h₀ hL hsz hp) (exp_pos _).le

theorem split_tail_scaled {l r : ℕ} (hl : 0 < l) (hr : 0 < r)
    {L : ℝ} (hL : 0 < L) (hsz : 4*(l:ℝ)*r ≤ (l+r)*L)
    {i j : ℕ} (hi : i ≤ l) (hj : j ≤ r) :
    amount l r i j * exp (4*(max (|offset l r i j|-1) 0)^2/L) ≤ (l+r).choose (i+j) := by
  rcases le_total 0 (offset l r i j) with h|h
  · rw [abs_of_nonneg h]
    exact split_tail_right hl hL hsz _ _ hi hj
  have he : -offset l r i j = offset r l j i := by
    apply mul_left_cancel₀ (by positivity : (l:ℝ)+r ≠ 0)
    rw [mul_neg,offset_id hl,add_comm (l:ℝ),offset_id hr]
    ring
  rw [abs_of_nonpos h,he,Nat.add_comm l r,Nat.add_comm i j,
    show amount l r i j = amount r l j i by unfold amount;ring]
  exact split_tail_right hr hL (by linarith only [hsz]) _ _ hj hi


theorem split_tail {l r : ℕ} (hl : 0 < l) (hr : 0 < r)
    {i j : ℕ} (hi : i ≤ l) (hj : j ≤ r) :
    amount l r i j * exp (4*(max (|offset l r i j|-1) 0)^2/(l+r)) ≤ (l+r).choose (i+j) :=
  split_tail_scaled hl hr (by positivity) (by linarith [sq_nonneg ((l:ℝ)-r)]) hi hj

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Real Finset

variable {k n : ℕ} {α β : Type*}

structure Parameters where
  n : ℕ
  alpha : ℝ
  p : ℕ
  q : ℕ
  center : ℝ
  C : ℝ
  rad : ℕ → ℝ
  hn : 4 ≤ n
  ha : 0 ≤ alpha
  hp : 6 ≤ p
  hpm : 16*((n:ℝ)^(alpha+1)) ≤ (2:ℝ)^p
  hq : 64*(2:ℝ)^p*((n:ℝ)^(alpha+2)) ≤ (2:ℝ)^q
  hcenter : center ∈ Set.Icc (0:ℝ) 1
  hc : 5 ≤ C
  hc' : 9*(alpha+2) ≤ C^2
  hr : ∀ m, |rad m - C*√(m*log n)| ≤ 1/256

namespace Parameters

variable (a : Parameters)

def radius (m : ℕ) := a.C * √(m*log a.n)

def Active (m w : ℕ) := m ≤ 2*a.p ∨ |(w:ℝ)-m*a.center| ≤ a.rad m

theorem rad_close (m : ℕ) : |a.rad m-a.radius m| ≤ 1/256 := a.hr m

theorem rad_sq (m : ℕ) :
    (a.radius m)^2 = a.C^2*m*log a.n := by
  have hn := a.hn
  have h : 0 ≤ log a.n := log_nonneg (by exact_mod_cast (by omega : 1 ≤ a.n))
  rw [radius,mul_pow,sq_sqrt (by positivity),mul_assoc]

theorem large {l r i : ℕ} (hi : i ≤ l) (hn : l+r ≤ a.n)
    (hb : l ≤ r+1) (h : ¬a.Active l i) :
    147 ≤ l+r ∧ 3 ≤ log a.n ∧ 100 ≤ a.radius (l+r) := by
  have hm := a.hp
  have hc := a.hc
  have hn' := a.hn
  have hx : (0:ℝ) < a.n := by exact_mod_cast (by omega : 0 < a.n)
  have h₀ : 2*a.p < l := lt_of_not_ge (fun hl => h (.inl hl))
  have h₁ : a.rad l < |(i:ℝ)-l*a.center| := lt_of_not_ge (fun hl => h (.inr hl))
  have h₂ : a.rad l < l := by
    have hle : (i:ℝ) ≤ l := by exact_mod_cast hi
    apply lt_of_lt_of_le h₁
    rw [abs_le]
    constructor <;> nlinarith [a.hcenter.1,a.hcenter.2,Nat.cast_nonneg (α := ℝ) i]
  have h₃ : a.radius l < l + 1/256 := by linarith [(abs_le.mp (a.rad_close l)).1]
  have h₄ : a.radius l ^ 2 < ((l:ℝ)+1/256)^2 :=
    pow_lt_pow_left₀ h₃ (by unfold radius;positivity) (by norm_num)
  rw [a.rad_sq] at h₄
  have hl : (13:ℝ) ≤ l := by exact_mod_cast (by omega : 13 ≤ l)
  have h₅ (b : ℕ) (h : (3:ℝ)^b ≤ a.n) : (b:ℝ) ≤ log a.n := by
    rw [le_log_iff_exp_le hx,← mul_one (b:ℝ),exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) _).trans h
  have h₆ : 2 ≤ log a.n := by
    have hh := h₅ 2 (by exact_mod_cast (by omega : 3^2 ≤ a.n))
    norm_num at hh;exact hh
  have h₇ (b : ℝ) (hb : 1 ≤ b) (hbl : b ≤ log a.n) :
      25*b*l < ((l:ℝ)+1/256)^2 := by
    apply lt_of_le_of_lt _ h₄
    rw [mul_right_comm (25:ℝ)]
    have h₁ : 25 ≤ a.C^2 := by nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) hbl (by linarith)
      (by positivity)
  have h₈ : 49 ≤ l := by
    have h' : (48:ℝ) < l := by nlinarith [h₇ 2 (by norm_num) h₆]
    exact_mod_cast (show 48 < l by exact_mod_cast h')
  have h₉ : 3 ≤ log a.n := by
    have hh := h₅ 3 (by exact_mod_cast (by omega : 3^3 ≤ a.n))
    norm_num at hh;exact hh
  have h₁₀ : 73 < l := by
    exact_mod_cast (show (73:ℝ) < l by nlinarith [h₇ 3 (by norm_num) h₉])
  refine ⟨by omega,h₉,?_⟩
  have hlen : (147:ℝ) ≤ ((l+r:ℕ):ℝ) := by exact_mod_cast (by omega : 147 ≤ l+r)
  unfold radius
  have hsq : 20 ≤ √(((l+r:ℕ):ℝ)*log a.n) :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  nlinarith

theorem excluded {l r i j : ℕ} (hi : i ≤ l) (hn : l+r ≤ a.n)
    (hb : l ≤ r+1) (hb' : r ≤ l+1) (hp : a.Active (l+r) (i+j)) (h : ¬a.Active l i) :
    a.radius (l+r)/5 ≤ |offset l r i j| := by
  obtain ⟨hm, _, hR⟩ := a.large hi hn hb h
  let m : ℝ := l+(r:ℝ)
  have hm' : 147 ≤ m := by unfold m; exact_mod_cast hm
  have hm₀ : 0 < m := by linarith
  let s : ℝ := l/m
  have hs : s*m = l := div_mul_cancel₀ _ hm₀.ne'
  have hs₀ : 0.496 ≤ s := by
    rw [show s = (l:ℝ)/m from rfl,le_div_iff₀ hm₀]
    have h' : (r:ℝ) ≤ l+1 := by exact_mod_cast hb'
    unfold m at *
    linarith
  have hs₁ : s ≤ 0.504 := by
    unfold s
    rw [div_le_iff₀ hm₀]
    have h' : (l:ℝ) ≤ r+1 := by exact_mod_cast hb
    unfold m at *
    linarith
  have hs₂ : (s+0.201)^2 ≤ s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs₀) (sub_nonneg.mpr hs₁)]
  have hs₃ : (s+0.201)*a.radius (l+r) ≤ a.radius l := by
    have hh : ((s+0.201)*a.radius (l+r))^2 ≤ (a.radius l)^2 := by
      rw [mul_pow]
      apply le_trans (mul_le_mul_of_nonneg_right hs₂ (sq_nonneg _))
      rw [a.rad_sq,a.rad_sq,Nat.cast_add]
      change s*(a.C^2*m*_) ≤ _
      rw [← mul_assoc, mul_left_comm, hs]
    have hc := a.hc
    exact le_of_sq_le_sq hh (by unfold radius;positivity)
  have hp' : |((i:ℝ)+j)-m*a.center| ≤ a.radius (l+r) + 1/256 := by
    have ht : |((i+j:ℕ):ℝ)-((l+r:ℕ):ℝ)*a.center| ≤ a.rad (l+r) :=
      hp.resolve_left (fun he => h (.inl (by omega)))
    push_cast at ht
    unfold m
    linarith [(abs_le.mp (a.rad_close (l+r))).2]
  have hh : |(i:ℝ)-l*a.center| ≤ |offset l r i j| + s*(a.radius (l+r) + 1/256) := by
    have he : (i:ℝ)-l*a.center = offset l r i j+s*((i+j)-m*a.center) := by
      rw [mul_sub,←mul_assoc s m,hs]
      unfold offset s m
      ring
    rw [he]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s)]
    gcongr
  have h₁ : a.rad l < |(i:ℝ)-l*a.center| := lt_of_not_ge (fun hl => h (.inr hl))
  linarith [(abs_le.mp (a.rad_close l)).1]

theorem thin {l r i j : ℕ} (hl : 0 < l) (hr : 0 < r) (hi : i ≤ l) (hj : j ≤ r)
    (hn : l+r ≤ a.n) (hb : l ≤ r+1) (hb' : r ≤ l+1)
    (hp : a.Active (l+r) (i+j)) (h : ¬a.Active l i) :
    amount l r i j * (25 * (a.n:ℝ)^(a.alpha+2)) ≤ (l+r).choose (i+j) := by
  obtain ⟨hm, hg, hR⟩ := a.large hi hn hb h
  have ho := a.excluded hi hn hb hb' hp h
  have ht : 0.19 * a.radius (l+r) ≤ max (|offset l r i j|-1) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have hx : (0:ℝ) < a.n := by exact_mod_cast (by omega : 0 < a.n)
  apply le_trans _ (split_tail hl hr hi hj)
  apply mul_le_mul_of_nonneg_left _ (by unfold amount;positivity)
  rw [rpow_def_of_pos hx,← exp_log (by norm_num : (0:ℝ) < 25),← exp_add,exp_le_exp]
  rw [le_div_iff₀ (by positivity)]
  have h₁ : log 25 ≤ (2/3) * log a.n := by
    have h' := log_le_log (by norm_num : (0:ℝ)<5^3)
      (by exact_mod_cast (by omega : 5^3 ≤ a.n) : (5:ℝ)^3 ≤ a.n)
    rw [show (25:ℝ)=5^2 by norm_num,log_pow]
    rw [log_pow] at h'
    norm_num at *
    linarith
  have h₂ : a.alpha+2+2/3 ≤ 4*0.19^2*a.C^2 := by nlinarith [a.hc',a.hc]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ log a.n)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_pow,a.rad_sq,Nat.cast_add]
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith :
    log 25+log a.n*(a.alpha+2) ≤ 4*0.19^2*a.C^2*log a.n) (by positivity))
  exact le_of_eq (by ring)

open scoped Classical

def A (l r w : ℕ) := (range (l+1)).filter fun i => i ≤ w ∧ w-i ≤ r
def rows (l r w : ℕ) :=
  (A l r w).filter fun i => a.Active l i ∧ a.Active r (w-i)

theorem vandermonde (l r w : ℕ) :
    ∑ i ∈ A l r w, amount l r i (w-i) = (l+r).choose w := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold amount
  push_cast
  refine sum_subset ?_ ?_
  · simp only [A,subset_iff,mem_filter,mem_range]
    omega
  intro i hi h
  simp only [A,mem_filter,mem_range] at *
  by_cases hl : l < i
  · simp [Nat.choose_eq_zero_of_lt hl]
  simp [Nat.choose_eq_zero_of_lt (by omega : r < w-i)]

def D : ℝ := (a.n:ℝ)^(a.alpha+1)

theorem npos : 0 < (a.n:ℝ) := by
  have := a.hn
  exact_mod_cast (by omega : 0 < a.n)

theorem Dge : 1 ≤ a.D := by
  have := a.hn
  exact one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a.n)) (by linarith [a.ha])

theorem discard {V U : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : U ⊆ V) (hcard : V.card ≤ a.n) (hf : 0 ≤ ∑ i ∈ V, f i)
    (ht : ∀ i ∈ V, i ∉ U → f i * (c*(a.n:ℝ)^(a.alpha+2)) ≤ ∑ j ∈ V, f j) :
    (1-1/(c*a.D))*(∑ i ∈ V, f i) ≤ ∑ i ∈ U, f i := by
  have hn := a.npos
  have hd := a.Dge
  have hs : (∑ i ∈ V \ U, f i)*(c*(a.n:ℝ)^(a.alpha+2)) ≤ a.n*(∑ j ∈ V, f j) := by
    rw [sum_mul]
    apply le_trans (sum_le_sum (fun i hi => ht i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card sdiff_subset).trans hcard) hf
  rw [show a.alpha+2=a.alpha+1+1 by ring, rpow_add_one hn.ne',← mul_assoc c,← mul_assoc] at hs
  rw [mul_comm (a.n:ℝ)] at hs
  have hh : (∑ i ∈ V \ U, f i) ≤ (∑ j ∈ V, f j)/(c*a.D) :=
    (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right hs hn)
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith [sum_sdiff h (f := f)]

theorem window_sum {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (hn : l+r ≤ a.n)
    (hb : l ≤ r+1) (hb' : r ≤ l+1) (hp : a.Active (l+r) w) :
    (1-1/(25*a.D))*((l+r).choose w:ℝ) ≤ ∑ i ∈ a.rows l r w, amount l r i (w-i) := by
  rw [← vandermonde]
  apply a.discard (by norm_num) (filter_subset _ _)
  · exact (card_filter_le _ _).trans (by rw [card_range]; omega)
  · rw [vandermonde];positivity
  intro i hi h
  rw [vandermonde]
  have hh : ¬(a.Active l i ∧ a.Active r (w-i)) := fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
  simp only [A,mem_filter,mem_range] at hi
  have he : i+(w-i) = w := by omega
  rcases not_and_or.mp hh with h'|h'
  · have ht := a.thin hl hr (by omega : i ≤ l) hi.2.2 hn hb hb' (he.symm ▸ hp) h'
    rwa [he] at ht
  have he' : w-i+i = w := by omega
  have ht := a.thin hr hl hi.2.2 (by omega : i ≤ l) (by omega) hb' hb (by rw [he', Nat.add_comm r l]; exact hp) h'
  rw [he',Nat.add_comm r l,show amount r l (w-i) i = amount l r i (w-i) by unfold amount;ring] at ht
  exact ht


/-- The distance between the recentered hypergeometric mean and the
precomputed window center still leaves a full deviation margin. -/
def Margin (a : Parameters) (m N w : ℕ) (B : ℝ) :=
  |(m:ℝ)*w/N-m*a.center| + B*√(m*log a.n) ≤ a.radius m

/-- A global weight perturbation of order sqrt(n log n) is harmless on
both sides of an unequal split. Use A = (1+M) C_dev and q = q_min. -/
theorem margin_of_deviation {m N w : ℕ} {A q B : ℝ} (hm : m ≤ N)
    (hn : 0 < N) (ha : 0 ≤ A) (hq : 0 < q) (hl : a.n*q/2 ≤ N)
    (hc : 2*A/√q+B ≤ a.C) (hw : |(w:ℝ)-N*a.center| ≤ A*√(a.n*log a.n)) :
    a.Margin m N w B := by
  have hn' := a.hn
  have hg : 0 ≤ log a.n := log_nonneg (by exact_mod_cast (by omega : 1 ≤ a.n))
  have he : m*(a.n:ℝ)*q ≤ 4*(N:ℝ)^2 := by
    have h : (m:ℝ) ≤ N := by exact_mod_cast hm
    have h' : (a.n:ℝ)*q ≤ 4*N := by linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [mul_assoc]
    exact le_trans (mul_le_mul h h' (by positivity) (by positivity)) (by apply le_of_eq;ring)
  have hr : (m:ℝ)/N*√(a.n*log a.n) ≤ 2/√q*√(m*log a.n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),div_pow,div_pow,sq_sqrt hq.le]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ m*log a.n by positivity)]
  have he' : (m:ℝ)*w/N-m*a.center = m/N*((w:ℝ)-N*a.center) := by field_simp
  unfold Margin radius
  rw [he',abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m/N)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _))
  rw [add_mul]
  apply add_le_add_left
  apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ m/N))
  rw [mul_left_comm,show 2*A/√q=A*(2/√q) by ring,mul_assoc A]
  exact mul_le_mul_of_nonneg_left hr ha

theorem unequal_thin {l r i j : ℕ} (hl : 0 < l) (hr : 0 < r) (hi : i ≤ l) (hj : j ≤ r)
    (hn : 25 ≤ a.n) (hg : 1 ≤ log a.n)
    {B : ℝ} (hb : 5 ≤ B) (hb' : 9*(a.alpha+2) ≤ B^2)
    (hp : a.Margin l (l+r) (i+j) B) (h : ¬a.Active l i) :
    amount l r i j * (25 * (a.n:ℝ)^(a.alpha+2)) ≤ (l+r).choose (i+j) := by
  have hlog : 0 ≤ log a.n := by linarith
  have hx : (0:ℝ) < a.n := a.npos
  have h₀ : 1 ≤ √(l * log a.n) := by
    apply one_le_sqrt.mpr
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hl) hg
  have h₁ : a.rad l < |(i:ℝ)-l*a.center| := lt_of_not_ge (fun he => h (.inr he))
  have h₂ := abs_add_le (offset l r i j) (l*((i:ℝ)+j)/(l+r)-l*a.center)
  rw [show offset l r i j + (l*((i:ℝ)+j)/(l+r)-l*a.center) = i-l*a.center by
    unfold offset; ring] at h₂
  unfold Margin at hp
  push_cast at hp
  have ht : B*√(l*log a.n)/2 ≤ max (|offset l r i j|-1) 0 := by
    apply le_trans _ (le_max_left _ _)
    linarith only [h₁,h₂,hp,(abs_le.mp (a.rad_close l)).1,
      mul_le_mul hb h₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ B)]
  have hsz : 4*(l:ℝ)*r ≤ ((l:ℝ)+r)*(4*l) := by nlinarith [sq_nonneg (l:ℝ)]
  apply le_trans _ (split_tail_scaled hl hr (by positivity) hsz hi hj)
  apply mul_le_mul_of_nonneg_left _ (by unfold amount; positivity)
  rw [rpow_def_of_pos hx,← exp_log (by norm_num : (0:ℝ) < 25),← exp_add,exp_le_exp]
  rw [le_div_iff₀ (by positivity)]
  have h₃ : log 25 ≤ log a.n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have h₄ : a.alpha+2+1 ≤ B^2/4 := by linarith [a.ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by have : 0 ≤ B := by linarith
                          positivity) ht 2) (by norm_num : (0:ℝ) ≤ 4))
  rw [div_pow,mul_pow,sq_sqrt (by positivity)]
  have hh : log 25+log a.n*(a.alpha+2) ≤ B^2/4*log a.n := by
    linarith only [h₃,mul_le_mul_of_nonneg_right h₄ hlog]
  linarith only [mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ l by positivity)]

theorem unequal_sum {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (hn : l+r ≤ a.n)
    (hn' : 25 ≤ a.n) (hg : 1 ≤ log a.n)
    {B : ℝ} (hb : 5 ≤ B) (hb' : 9*(a.alpha+2) ≤ B^2)
    (hL : a.Margin l (l+r) w B) (hR : a.Margin r (l+r) w B) :
    (1-1/(25*a.D))*((l+r).choose w:ℝ) ≤ ∑ i ∈ a.rows l r w, amount l r i (w-i) := by
  rw [← vandermonde]
  apply a.discard (by norm_num) (filter_subset _ _)
  · exact (card_filter_le _ _).trans (by rw [card_range]; omega)
  · rw [vandermonde]; positivity
  intro i hi h
  rw [vandermonde]
  have hh : ¬(a.Active l i ∧ a.Active r (w-i)) := fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
  simp only [A,mem_filter,mem_range] at hi
  have he : i+(w-i) = w := by omega
  rcases not_and_or.mp hh with h'|h'
  · have ht := a.unequal_thin hl hr (by omega : i ≤ l) hi.2.2 hn' hg hb hb'
      (by rw [he]; exact hL) h'
    rwa [he] at ht
  have he' : w-i+i = w := by omega
  have ht := a.unequal_thin hr hl hi.2.2 (by omega : i ≤ l) hn' hg hb hb'
    (by rw [he',Nat.add_comm r l]; exact hR) h'
  rw [he',Nat.add_comm r l,show amount r l (w-i) i = amount l r i (w-i) by unfold amount; ring] at ht
  exact ht


def bits (n : ℕ) (x : ℝ) := ⌈x * logb 2 n⌉₊

theorem bits_le (x : ℝ) (hn : 4 ≤ n) : (n:ℝ)^x ≤ (2:ℝ)^bits n x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil (x*logb 2 n))
  rw [← logb_rpow_eq_mul_logb_of_pos hn',rpow_logb (by norm_num) (by norm_num)
    (by positivity),rpow_natCast] at h
  simpa only [logb_rpow_eq_mul_logb_of_pos hn',bits] using h

def constant (x : ℝ) := max 5 (⌈3*√(x+2)⌉₊:ℝ)

/-- Instantiation with the ceiling schedules and either permitted radius rule. -/
def schedule (n : ℕ) (x y : ℝ) (R : ℕ → ℝ) (hn : 4 ≤ n) (hx : 0 ≤ x)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hr : ∀ m, |R m - constant x*√(m*log n)| ≤ 1/256) :
    Parameters where
  n := n
  alpha := x
  center := y
  C := constant x
  rad := R
  hn := hn
  ha := hx
  p := bits n (x+1)+4
  q := bits n (x+1)+4+bits n (x+2)+6
  hcenter := hy
  hr := hr
  hc := le_max_left _ _
  hc' := by
    have h : 3*√(x+2) ≤ constant x :=
      (Nat.le_ceil _).trans (le_max_right _ _)
    nlinarith [sq_sqrt (by linarith : 0 ≤ x+2),sqrt_nonneg (x+2)]
  hp := by
    have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : (4:ℝ) ≤ 2^bits n (x+1) :=
      h₁.trans ((by simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by linarith) (by linarith : 1 ≤ x+1) : (n:ℝ) ≤ (n:ℝ)^(x+1)).trans (bits_le _ hn))
    by_contra! h
    have h₃ : bits n (x+1) ≤ 1 := by omega
    have h₄ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₃
    norm_num at h₄
    linarith
  hpm := by
    rw [pow_add,mul_comm]
    exact mul_le_mul (bits_le _ hn) (by norm_num) (by norm_num) (by positivity)
  hq := by
    rw [pow_add _ _ 6,pow_add _ (_+4),mul_comm _ ((2:ℝ)^6),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (bits_le _ hn)
      (by positivity) (by positivity)

end Parameters
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Real Finset
def FloatCount.Good (x : FloatCount) (p : ℕ) :=
  0 < x.mant ∧ x.mant < 2^p ∧ (0 < x.exp → 2^p ≤ 2*x.mant)
theorem rounded {p v cut : ℕ} (hp : 0 < p) (hv : 0 < v)
    (hc : 0 < cut → 2^p ≤ 2*v) : (roundDown p v cut).Good p ∧
    2^p*(v*2^cut) ≤ 2*(v*2^cut)+2^p*(roundDown p v cut).value := by
  let s := shift p v
  have hs : s ≤ Nat.log 2 v := by unfold s shift;omega
  have hm : 0 < v/2^s :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2^s)).mpr (by
      simpa using Nat.pow_le_of_le_log hv.ne' hs)
  have h₁ (h : 0 < s) : 2^(p-1)*2^s ≤ v := by
    rw [← pow_add]
    apply Nat.pow_le_of_le_log hv.ne'
    unfold s shift at *
    omega
  have h₂ : 2^p = 2*2^(p-1) := by
    rw [←pow_succ',Nat.sub_add_cancel hp]
  refine ⟨⟨hm,round_mant _ _ _,?_⟩,?_⟩
  · change 0 < cut+s → 2^p ≤ 2*(v/2^s)
    by_cases h : s=0
    · simpa [h] using hc
    intro _
    rw [h₂]
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by positivity)).mpr (h₁ (by omega)))
  · have h : 2^p*v ≤ 2*v+2^p*(v/2^s*2^s) := by
      by_cases h : s=0
      · simp [h]
      have he := Nat.mod_add_div v (2^s)
      have hl : 2^p*(v%2^s) ≤ 2*v := by
        rw [h₂,mul_assoc]
        exact Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ (Nat.mod_lt v (by positivity)).le).trans (h₁ (by omega)))
      calc
        _ = 2^p*(v%2^s+2^s*(v/2^s)) := by rw [he]
        _ ≤ _ := by rw [mul_add,mul_comm (2^s)];gcongr
    change _ ≤ _+2^p*(v/2^s*2^(cut+s))
    rw [Nat.add_comm cut s,pow_add]
    simpa only [add_mul,mul_assoc] using Nat.mul_le_mul_right (2^cut) h

namespace Table

variable (T : Table)
def prod (i : ℕ) : ℕ := (T.left i).value * (T.right i).value
def raw := ∑ i ∈ T.rows, T.prod i

theorem prod_eq (i : ℕ) :
    T.prod i = (T.left i).mant*(T.right i).mant*2^T.exponent i := by
  unfold prod FloatCount.value exponent
  rw [pow_add]
  ring

theorem prod_kept {i q : ℕ} (hi : i ∈ T.kept q) :
    T.prod i = T.term q i * 2^T.cut q := by
  rw [T.prod_eq,term,mul_assoc _ (2^_) (2^_),←pow_add,
    Nat.sub_add_cancel (mem_filter.mp hi).2]

theorem scaled_eq (q : ℕ) :
    T.scaled q * 2^T.cut q = ∑ i ∈ T.kept q, T.prod i := by
  rw [scaled,sum_mul]
  exact sum_congr rfl (fun _ hi => (T.prod_kept hi).symm)

variable {T} {p q : ℕ}

def Good (T : Table) (p : ℕ) := ∀ i ∈ T.rows, (T.left i).Good p ∧ (T.right i).Good p

theorem big (h : T.Good p) {i : ℕ} (hi : i ∈ T.rows) (he : 0 < T.exponent i) :
    2^p ≤ 2*((T.left i).mant*(T.right i).mant) := by
  obtain ⟨⟨hl,_,hL⟩,⟨hr,_,hR⟩⟩ := h _ hi
  unfold exponent at he
  by_cases h₀ : 0 < (T.left i).exp
  · exact (hL h₀).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hr))
  exact (hR (by omega)).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hl))

theorem scaled_pos (h : T.Good p) (hu : T.rows.Nonempty) (q : ℕ) :
    0 < T.scaled q ∧ (0 < T.cut q → 2^p ≤ 2*T.scaled q) := by
  obtain ⟨i,hi,ht⟩ := exists_mem_eq_sup T.rows hu T.exponent
  have he : T.cut q ≤ T.exponent i := by unfold cut;omega
  have hk : i ∈ T.kept q := mem_filter.mpr ⟨hi,he⟩
  obtain ⟨⟨hl,_⟩,⟨hr,_⟩⟩ := h _ hi
  have hh : (T.left i).mant*(T.right i).mant ≤ T.scaled q :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(T.exponent i-T.cut q))).trans
      (single_le_sum (f := T.term q) (fun _ _ => Nat.zero_le _) hk)
  exact ⟨(Nat.mul_pos hl hr).trans_le hh,fun hc =>
    (big h hi (hc.trans_le he)).trans (Nat.mul_le_mul_left _ hh)⟩

theorem omitted (h : T.Good p) {i : ℕ} (hi : i ∈ T.rows) (hk : i ∉ T.kept q) :
    T.prod i * 2^q ≤ 2^p*(2*T.raw) := by
  have hd : T.exponent i < T.cut q :=
    lt_of_not_ge (fun he => hk (mem_filter.mpr ⟨hi,he⟩))
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup T.rows ⟨i,hi⟩ T.exponent
  unfold cut at hd
  have he : T.exponent i + q ≤ T.exponent j := by omega
  have hb : 2^p*2^T.exponent j ≤ 2*T.raw := by
    apply le_trans _ (Nat.mul_le_mul_left 2
      (single_le_sum (f := T.prod) (fun _ _ => Nat.zero_le _) hj))
    rw [T.prod_eq,←mul_assoc]
    exact Nat.mul_le_mul_right _ (big h hj (by omega))
  rw [T.prod_eq,mul_assoc _ (2^_) (2^_),←pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ hb)
  rw [←mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (h i hi).1.2.1.le (h i hi).2.2.1.le)
    (Nat.pow_le_pow_right (by decide) he)

variable (a : Parameters)

theorem truncation (h : T.Good a.p) (hn : T.rows.card ≤ a.n) :
    (1-1/(32*a.D))*(T.raw:ℝ) ≤ ((T.scaled a.q*2^T.cut a.q:ℕ):ℝ) := by
  rw [T.scaled_eq,raw,Nat.cast_sum,Nat.cast_sum]
  apply a.discard (by norm_num) (filter_subset _ _) hn (by positivity)
  intro i hi hk
  rw [← Nat.cast_sum]
  change _ ≤ (T.raw:ℝ)
  have h₁ : (T.prod i:ℝ)*2^a.q ≤ (2:ℝ)^a.p*(2*T.raw) := by
    exact_mod_cast omitted h hi hk
  have h₂ := mul_le_mul_of_nonneg_left a.hq (Nat.cast_nonneg (α := ℝ) (T.prod i))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^a.p*2)
  linarith

theorem merged (hn : T.rows.card ≤ a.n) (hu : T.rows.Nonempty) (hg : T.Good a.p) :
    (T.parent a.p a.q).Good a.p ∧
    (1-1/(8*a.D))*(1-1/(32*a.D))*(T.raw:ℝ) ≤ (T.parent a.p a.q).value := by
  obtain ⟨hv,hc⟩ := scaled_pos hg hu a.q
  obtain ⟨hg',hr⟩ := rounded (by have := a.hp;omega : 0 < a.p) hv hc
  refine ⟨hg',?_⟩
  have hd := a.Dge
  have h₀ : 0 ≤ 1 - 1/(8*a.D) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (truncation a hg hn) h₀)
  let v : ℝ := ((T.scaled a.q*2^T.cut a.q:ℕ):ℝ)
  have hr' : 2^a.p*v ≤ 2*v+2^a.p*((T.parent a.p a.q).value:ℝ) := by
    unfold v parent
    exact_mod_cast hr
  have h₁ : 2/(2:ℝ)^a.p ≤ 1/(8*a.D) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show 16*a.D ≤ 2^a.p from a.hpm]
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h₁ 1)
    (by unfold v;positivity : 0 ≤ v))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^a.p)
  rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]
  linarith

end Table
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
end
