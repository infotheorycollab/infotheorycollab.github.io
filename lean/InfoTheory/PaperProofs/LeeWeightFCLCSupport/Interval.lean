module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat

/-! Cyclic interval geometry, extremal sums and reduction to stabilized chains. -/
@[expose] public section
noncomputable section

/-! ## Interval -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset

variable {q : ℕ} [NeZero q]

abbrev half (q : ℕ) := q / 2

def lee (x : ZMod q) := min x.val (q - x.val)

def delta (q : ℕ) : ℝ := (half q : ℝ) * (1 - (half q : ℝ) / q)

def indicator (a s : ZMod q) : ℝ := if (a-s).val < half q then 1 else 0

def phi (a s : ZMod q) : ℝ := indicator a s - (half q : ℝ) / q

/-- The last interval convention matters at the antipode of an even cycle. -/
theorem count_initial (b : ZMod q) (k : ℕ) (hk : k ≤ q) :
    (∑ s : ZMod q, if (b-s).val < k then (1:ℝ) else 0) = k := by
  rw [sum_boole]
  have hc : (univ.filter (fun s : ZMod q => (b-s).val < k)).card =
      (range k).card := by
    refine card_bij (fun s _ => (b-s).val) ?_ ?_ ?_
    · exact fun s hs => mem_range.mpr (mem_filter.mp hs).2
    · intro s _ t _ h
      exact sub_right_inj.mp (ZMod.val_injective q h)
    · intro n hn
      have hn' := mem_range.mp hn
      have he : (b - (b - (n : ZMod q))).val = n := by
        rw [sub_sub_cancel, ZMod.val_natCast_of_lt (hn'.trans_le hk)]
      exact ⟨b - n, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hn'⟩, he⟩
  rw [hc, card_range]

theorem indicator_mass (b : ZMod q) : ∑ s, indicator b s = (half q : ℝ) :=
  count_initial b _ (Nat.div_le_self _ _)

theorem indicator_mass' (s : ZMod q) : ∑ a, indicator a s = (half q : ℝ) := by
  let e : ZMod q ≃ ZMod q := ⟨fun a => s - a, fun a => s - a,
    fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩
  rw [← indicator_mass (0 : ZMod q), ← Equiv.sum_comp e (indicator 0)]
  refine sum_congr rfl fun a _ => ?_
  have he : 0 - e a = a - s := by change 0 - (s-a) = a-s; abel
  unfold indicator
  rw [he]

theorem centered (s : ZMod q) : ∑ a, phi a s = 0 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [phi, sum_sub_distrib, indicator_mass', sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp
  ring

theorem centered_vector : (∑ a : ZMod q, phi a) = 0 := by
  funext s
  rw [Finset.sum_apply]
  exact centered s

theorem overlap_short (a b : ZMod q) (hd : (a-b).val ≤ half q) :
    ∑ s, indicator a s * indicator b s = ((half q - (a-b).val : ℕ) : ℝ) := by
  rw [← count_initial b _ (by unfold half; omega)]
  refine sum_congr rfl fun s _ => ?_
  by_cases hb : (b-s).val < half q
  · have hn : (a-b).val + (b-s).val < q := by unfold half at *; omega
    have ha : (a-s).val = (a-b).val + (b-s).val := by
      simpa only [sub_add_sub_cancel] using ZMod.val_add_of_lt hn
    have hi : (a-s).val < half q ↔ (b-s).val < half q - (a-b).val := by omega
    simp only [indicator, ite_eq_left hb, mul_one, hi]
  · have ht : ¬ (b-s).val < half q - (a-b).val := by omega
    simp [indicator, hb, ht]

theorem overlap (a b : ZMod q) :
    ∑ s, indicator a s * indicator b s = (half q : ℝ) - lee (a-b) := by
  by_cases hd : (a-b).val ≤ half q
  · have h : lee (a-b) = (a-b).val := by unfold lee; unfold half at hd; omega
    rw [overlap_short a b hd, Nat.cast_sub hd, h]
  · have hz : a-b ≠ 0 := by intro h; simp [h] at hd
    have he : (b-a).val = q - (a-b).val := by
      rw [← neg_sub, ZMod.neg_val, ite_eq_right hz]
    have ht : (b-a).val ≤ half q := by unfold half at *; omega
    have h : lee (a-b) = (b-a).val := by unfold lee; unfold half at hd; omega
    simp_rw [mul_comm (indicator a _)]
    rw [overlap_short b a ht, Nat.cast_sub ht, h]

theorem gram (a b : ZMod q) : ∑ s, phi a s * phi b s = delta q - lee (a-b) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let c : ℝ := (half q : ℝ) / q
  have h (s : ZMod q) : phi a s * phi b s =
      indicator a s * indicator b s - indicator a s * c - indicator b s * c + c*c := by
    unfold phi; change (indicator a s - c) * (indicator b s - c) = _; ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_mul, indicator_mass, overlap,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  unfold delta c
  field_simp
  ring

theorem norm_sq (a : ZMod q) : ∑ s, phi a s ^ 2 = delta q := by
  simpa [sq, lee] using gram a a

theorem distance_sq (a b : ZMod q) :
    ∑ s, (phi a s - phi b s)^2 = 2 * (lee (a-b) : ℝ) := by
  have h (s : ZMod q) : (phi a s - phi b s)^2 =
      phi a s^2 + phi b s^2 - 2 * (phi a s * phi b s) := by ring
  simp only [h, sum_sub_distrib, sum_add_distrib, norm_sq, ← mul_sum, gram]
  ring

theorem diameter_sq :
    ∑ s : ZMod q, (phi 0 s - phi (half q : ZMod q) s)^2 = 2 * (half q : ℝ) := by
  have hq := NeZero.pos q
  have h : lee ((half q : ZMod q) - 0) = half q := by
    rw [sub_zero, lee, ZMod.val_natCast_of_lt (by unfold half; omega)]
    unfold half; omega
  have hr (s : ZMod q) : (phi 0 s - phi (half q : ZMod q) s)^2 =
      (phi (half q : ZMod q) s - phi 0 s)^2 := by ring
  simp_rw [hr]
  rw [distance_sq, h]

variable {ι : Type} [Fintype ι]

def leeDist (x y : ι → ZMod q) : ℕ := ∑ i, lee (x i - y i)

theorem word_gram (x y : ι → ZMod q) :
    ∑ i, ∑ s, phi (x i) s * phi (y i) s =
      Fintype.card ι * delta q - leeDist x y := by
  simp [gram, sum_sub_distrib, nsmul_eq_mul, leeDist]

theorem word_norm_sq (x : ι → ZMod q) :
    ∑ i, ∑ s, phi (x i) s ^ 2 = Fintype.card ι * delta q := by
  simp [norm_sq, nsmul_eq_mul]

theorem word_distance_sq (x y : ι → ZMod q) :
    ∑ i, ∑ s, (phi (x i) s - phi (y i) s)^2 = 2 * (leeDist x y : ℝ) := by
  simp [distance_sq, leeDist, mul_sum]

def count (x : ι → ZMod q) (s : ZMod q) : ℕ :=
  (univ.filter fun i => (x i-s).val < half q).card

omit [NeZero q] in
theorem count_real (x : ι → ZMod q) (s : ZMod q) :
    (count x s : ℝ) = ∑ i, indicator (x i) s := by
  rw [count]
  simp only [indicator, sum_boole]

theorem counts_sum (x : ι → ZMod q) :
    ∑ s, (count x s : ℝ) = (Fintype.card ι : ℝ) * half q := by
  simp_rw [count_real]
  rw [sum_comm]
  simp [indicator_mass, nsmul_eq_mul]

theorem moment_identity (x : ι → ZMod q) :
    ∑ i, ∑ j, (lee (x i - x j) : ℝ) =
      (Fintype.card ι : ℝ)^2 * half q - ∑ s, (count x s : ℝ)^2 := by
  have h (i j : ι) : (lee (x i - x j) : ℝ) =
      (half q : ℝ) - ∑ s, indicator (x i) s * indicator (x j) s := by
    rw [overlap]; ring
  simp_rw [h, sum_sub_distrib]
  congr 1
  · simp [nsmul_eq_mul, sq, mul_assoc]
  · rw [sum_comm_cycle]
    refine sum_congr rfl fun s _ => ?_
    rw [count_real, sq, sum_mul]
    exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

theorem square_lower (a n : ℕ) :
    (2*(a:ℝ)+1)*n - (a:ℝ)*(a+1) ≤ (n:ℝ)^2 := by
  rcases Nat.lt_or_ge a n with h | h
  · have h' : (a:ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (n:ℝ)-a by linarith)]
  · have h' : (n:ℝ) ≤ a := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (a:ℝ)+1-n by linarith)]

theorem window_upper (x : ι → ZMod q) :
    let M := Fintype.card ι
    let v := M * half q % q
    (q : ℝ) * (∑ i, ∑ j, (lee (x i - x j) : ℝ)) ≤
      (M:ℝ)^2 * (half q:ℝ) * ((q:ℝ) - half q) - v * ((q:ℝ) - v) := by
  intro M v
  let a := M * half q / q
  have he : (v:ℝ) + q * (a:ℝ) = (M:ℝ) * half q := by
    exact_mod_cast Nat.mod_add_div (M * half q) q
  have hl := sum_le_sum (s := (univ : Finset (ZMod q))) (fun s _ => square_lower a (count x s))
  rw [sum_sub_distrib, ← mul_sum, counts_sum, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul] at hl
  rw [moment_identity]
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hv : (v:ℝ) = (M:ℝ) * half q - q * (a:ℝ) := by linarith
  rw [hv]
  unfold M
  refine (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hl ((Fintype.card ι : ℝ)^2 * half q)) hq).trans_eq ?_
  ring

/-- Equality certificate, reducing the Sturmian construction to counts of cyclic windows. -/
theorem balanced_window (x : ι → ZMod q)
    (hbal : ∀ s, count x s = Fintype.card ι * half q / q ∨
      count x s = Fintype.card ι * half q / q + 1) :
    let M := Fintype.card ι
    let v := M * half q % q
    (q : ℝ) * (∑ i, ∑ j, (lee (x i - x j) : ℝ)) =
      (M:ℝ)^2 * (half q:ℝ) * ((q:ℝ) - half q) - v * ((q:ℝ) - v) := by
  intro M v
  let a := M * half q / q
  have he : (v:ℝ) + q * (a:ℝ) = (M:ℝ) * half q := by
    exact_mod_cast Nat.mod_add_div (M * half q) q
  have hl (s : ZMod q) : (count x s : ℝ)^2 =
      (2*(a:ℝ)+1) * count x s - (a:ℝ)*(a+1) := by
    have h : count x s = a ∨ count x s = a+1 := hbal s
    rcases h with h | h <;> rw [h] <;> push_cast <;> ring
  have hv : (v:ℝ) = (M:ℝ) * half q - q * (a:ℝ) := by linarith
  rw [moment_identity, hv]
  simp_rw [hl]
  rw [sum_sub_distrib, ← mul_sum, counts_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  unfold M
  ring

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Sturmian -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q M : ℕ} [NeZero q]

def spaced (q M : ℕ) (i : Fin M) : ZMod q := ↑(i.val*q/M)
def pre (q M s : ℕ) := (s*M + (q-1))/q
def pairSum (x : Fin M → ZMod q) : ℝ :=
  ∑ i, ∑ j, if i < j then (lee (x i - x j) : ℝ) else 0
def optimumSum (q M : ℕ) : ℝ :=
  let v := M * half q % q
  M^2 * delta q / 2 - v * ((q:ℝ) - v) / (2*q)

theorem initial (s : ℕ) (hs : s ≤ q) :
    (∑ i : Fin M, if (spaced q M i).val < s then 1 else 0) = pre q M s := by
  have hq := NeZero.pos q
  have hc (i : Fin M) : (spaced q M i).val < s ↔ i.val < pre q M s := by
    have hM : 0 < M := i.pos
    unfold spaced pre
    rw [ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul hM).mpr
      (by rw [mul_comm q]; exact Nat.mul_lt_mul_of_pos_right i.isLt hq)),
      Nat.div_lt_iff_lt_mul hM, ← Nat.succ_le_iff, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hq,
      Nat.succ_mul]
    omega
  have hp : pre q M s ≤ M := by
    unfold pre
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hq, Nat.succ_mul, mul_comm M]
    have := Nat.mul_le_mul_right M hs
    omega
  simp only [hc, sum_boole, Nat.cast_id]
  conv_rhs => rw [← card_range (pre q M s)]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    exact ⟨⟨i, (mem_range.mp hi).trans_le hp⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩

theorem sub_value (x s : ZMod q) :
    (x-s).val = if s.val ≤ x.val then x.val - s.val else q - (s.val - x.val) := by
  split
  · exact ZMod.val_sub ‹_›
  · have h : s-x ≠ 0 := sub_ne_zero.mpr (by intro he; subst x; omega)
    rw [← neg_sub, ZMod.neg_val, ite_eq_right h, ZMod.val_sub (by omega)]

theorem spaced_count (s : ZMod q) :
    count (spaced q M) s + pre q M s.val = pre q M (s.val + half q) := by
  have hc : count (spaced q M) s =
      ∑ i : Fin M, if (spaced q M i-s).val < half q then 1 else 0 := by
    simp [count]
  have hs := s.val_lt
  have hq := NeZero.pos q
  rw [hc, ← initial _ hs.le, ← sum_add_distrib]
  by_cases hw : s.val + half q ≤ q
  · rw [← initial _ hw]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_value]
    have := (spaced q M i).val_lt
    split_ifs <;> omega
  · let u := s.val + half q - q
    have hu : u ≤ q := by unfold u half; omega
    have he : pre q M (s.val + half q) = pre q M u + M := by
      rw [show s.val + half q = u + q by unfold u; omega]
      unfold pre
      rw [Nat.add_mul, Nat.add_right_comm, Nat.add_mul_div_left _ _ hq]
    rw [he, ← initial _ hu]
    conv_rhs => rhs; rw [show M = ∑ _ : Fin M, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := (spaced q M i).val_lt
    rw [sub_value]
    unfold u half at *
    split_ifs <;> omega

theorem balanced (s : ZMod q) :
    count (spaced q M) s = M * half q / q ∨
    count (spaced q M) s = M * half q / q + 1 := by
  have hq := NeZero.pos q
  have he := spaced_count (M := M) s
  have h (n : ℕ) : pre q M n * q ≤ n*M + (q-1) ∧
      n*M + (q-1) < pre q M n * q + q := by
    have hd := Nat.mod_add_div (n*M+(q-1)) q
    have := Nat.mod_lt (n*M+(q-1)) hq
    unfold pre
    rw [mul_comm q] at hd
    omega
  have h1 := h s.val
  have h2 := h (s.val + half q)
  rw [Nat.add_mul, mul_comm (half q)] at h2
  have h3 := congrArg (· * q) he
  simp only [Nat.add_mul] at h3
  have hd := Nat.mod_add_div (M*half q) q
  rw [mul_comm q] at hd
  have := Nat.mod_lt (M*half q) hq
  rcases lt_trichotomy (count (spaced q M) s) (M*half q / q) with hl | hl | hl
  · have hh := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hh
    omega
  · exact Or.inl hl
  · by_contra! hh
    have hx := Nat.mul_le_mul_right q (show M*half q/q+1+1 ≤ count (spaced q M) s by omega)
    rw [Nat.succ_mul, Nat.succ_mul] at hx
    omega

theorem lee_symm (x y : ZMod q) : lee (x-y) = lee (y-x) := by
  unfold lee
  rw [sub_value, sub_value y x]
  have := x.val_lt
  have := y.val_lt
  split_ifs <;> omega

theorem unordered (x : Fin M → ZMod q) :
    2 * pairSum x = ∑ i, ∑ j, (lee (x i - x j) : ℝ) := by
  rw [two_mul, pairSum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.not_gt]
  · subst j; simp [lee]
  · simp [h, h.not_gt, lee_symm (x j) (x i)]

theorem scaled_optimum :
    (q:ℝ)*(2 * optimumSum q M) =
      (M:ℝ)^2 * (half q:ℝ) * ((q:ℝ) - half q) -
      ↑(M * half q % q) * ((q:ℝ) - ↑(M * half q % q)) := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold optimumSum delta
  dsimp
  field_simp

theorem sturmian :
    IsGreatest (Set.range (pairSum (M := M) (q := q))) (optimumSum q M) := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  constructor
  · refine ⟨spaced q M, ?_⟩
    apply mul_left_cancel₀ (show (q:ℝ) * 2 ≠ 0 from mul_ne_zero hp.ne' two_ne_zero)
    rw [mul_assoc, mul_assoc, unordered, scaled_optimum]
    simpa only [Fintype.card_fin] using
      balanced_window (spaced q M) (by simpa using balanced (M := M) (q := q))
  · rintro _ ⟨x, rfl⟩
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < q * 2 from mul_pos hp zero_lt_two)
    rw [mul_assoc, mul_assoc, unordered, scaled_optimum]
    simpa only [Fintype.card_fin] using window_upper x

theorem even_sum (he : 2 ∣ q) :
    optimumSum q M = (half q : ℝ) * ↑(M/2 : ℕ) * ↑((M+1)/2 : ℕ) := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hpq := NeZero.pos q
  have hn : q = 2 * half q := by unfold half; omega
  have hq : (q:ℝ) = 2 * (half q:ℝ) := by exact_mod_cast hn
  apply mul_left_cancel₀ (show (q:ℝ) * 2 ≠ 0 from mul_ne_zero hp.ne' two_ne_zero)
  rw [mul_assoc, scaled_optimum]
  have hm : M * half q % q = M%2 * half q := by
    have hl : M%2 * half q < q := by
      have : M%2 = 0 ∨ M%2 = 1 := by omega
      rcases this with h|h <;> rw [h] <;> simp only [zero_mul, one_mul] <;> omega
    rw [show M*half q = M%2 * half q + q * (M/2) by
          calc
            _ = (M%2 + 2*(M/2))*half q := by rw [Nat.mod_add_div]
            _ = _ := by rw [show q * (M/2) = 2 * half q * (M/2) from congrArg (· * (M/2)) hn]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  rw [hm, hq]
  rcases (show M%2 = 0 ∨ M%2 = 1 by omega) with h|h
  · have hh : (M:ℝ) = 2 * ↑(M/2 : ℕ) := by exact_mod_cast (show M = 2*(M/2) by omega)
    rw [h, show (M+1)/2 = M/2 by omega]
    push_cast
    rw [hh]; ring
  · have hh : (M:ℝ) = 2 * ↑(M/2 : ℕ) + 1 := by exact_mod_cast (show M = 2*(M/2)+1 by omega)
    rw [h, show (M+1)/2 = M/2 + 1 by omega]
    push_cast
    rw [hh]; ring

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Chain -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q k t T r n : ℕ} [NeZero q]

abbrev Word (q r : ℕ) := Fin r → ZMod q
def wt (x : Word q k) := ∑ i, lee (x i)
def gap (a b : ℕ) := a - b + (b - a)
inductive Mode | wt | sep | bin

def Shape (m : Mode) (T : ℕ) (p : ℕ → Word q r) : Prop :=
  match m with
  | .wt => True
  | .bin => ∃ b : ℕ → Word q r, p = fun i => b (i/T)
  | .sep => ∃ a b : ℕ, ∃ e : r = a+b, ∃ u : ℕ → Word q a, ∃ v : ℕ → Word q b,
      p = fun i j => Fin.append (u (i%T)) (v (i/T)) (Fin.cast e j)

def Encoder (m : Mode) (q T t k r : ℕ) [NeZero q] : Prop :=
  ∃ p : Word q k → Word q r,
    (m = .wt ∨ ∃ c : ℕ → Word q r, Shape m T c ∧ ∀ x, p x = c (wt x)) ∧
    ∀ x y, wt x/T ≠ wt y/T → 2*t+1 ≤ leeDist x y + leeDist (p x) (p y)

def Prefix (T t n : ℕ) (p : ℕ → Word q r) : Prop :=
  ∀ i j, i ≤ n → j ≤ n → i/T ≠ j/T → 2*t+1 ≤ gap i j + leeDist (p i) (p j)

def Chain (T t : ℕ) (p : ℕ → Word q r) : Prop :=
  ∀ i j, i/T ≠ j/T → 2*t+1 ≤ gap i j + leeDist (p i) (p j)

def Feasible (m : Mode) (q T t r : ℕ) [NeZero q] :=
  ∃ p : ℕ → Word q r, Shape m T p ∧ Chain T t p

def finiteMin (m : Mode) (q T t k : ℕ) [NeZero q] :=
  sInf {r | Encoder m q T t k r}
def red (m : Mode) (q T t : ℕ) [NeZero q] :=
  sInf {r | Feasible m q T t r}

variable {m : Mode}

omit [NeZero q] in
theorem lee_bound (x : ZMod q) : lee x ≤ half q := by
  unfold lee half; omega

theorem lee_lip (x y : ZMod q) : lee x ≤ lee y + lee (x-y) := by
  unfold lee
  rw [sub_value]
  have hx := x.val_lt
  have hy := y.val_lt
  split <;> omega

theorem lee_nat {x y : ℕ} (hx : x ≤ half q) (hy : y ≤ half q) :
    lee ((x : ZMod q) - (y : ZMod q)) = gap x y := by
  have hq := NeZero.pos q
  unfold half at *
  unfold lee gap
  rw [sub_value, ZMod.val_natCast_of_lt (by omega : x < q),
    ZMod.val_natCast_of_lt (by omega : y < q)]
  split <;> omega

theorem dist_symm (x y : Word q k) : leeDist x y = leeDist y x :=
  sum_congr rfl (fun _ _ => lee_symm _ _)

omit [NeZero q] in
theorem dist_bound (x y : Word q k) : leeDist x y ≤ k * half q := by
  simpa [leeDist] using sum_le_sum (s := (univ : Finset (Fin k)))
    (fun i _ => lee_bound (x i-y i))

omit [NeZero q] in
theorem wt_bound (x : Word q k) : wt x ≤ k * half q := by
  simpa [wt] using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => lee_bound (x i))

theorem wt_lip (x y : Word q k) : gap (wt x) (wt y) ≤ leeDist x y := by
  have h (a b : Word q k) : wt a ≤ wt b + leeDist a b := by
    simpa [wt, leeDist, sum_add_distrib] using sum_le_sum (s := univ)
      (fun i _ => lee_lip (a i) (b i))
  have h₁ := h x y
  have h₂ := h y x
  rw [dist_symm] at h₂
  unfold gap
  omega

def path (q : ℕ) : (k : ℕ) → ℕ → Word q k
  | 0, _ => Fin.elim0
  | k+1, w => Fin.cons (↑(min w (half q))) (path q k (w - half q))

theorem wt_path {i : ℕ} (hi : i ≤ k*half q) : wt (path q k i) = i := by
  induction k generalizing i with
  | zero => simp at hi; simp [wt, hi]
  | succ k ih =>
    rw [Nat.succ_mul] at hi
    have hh : i - half q ≤ k*half q := by omega
    have hp := NeZero.pos q
    have ha : min i (half q) < q := by unfold half; omega
    rw [wt, Fin.sum_univ_succ]
    simp only [path, Fin.cons_zero, Fin.cons_succ]
    have he := ih hh
    unfold wt at he
    rw [he, lee, ZMod.val_natCast_of_lt ha]
    unfold half at *
    omega

theorem path_dist {i j : ℕ} (hi : i ≤ k*half q) (hj : j ≤ k*half q) :
    leeDist (path q k i) (path q k j) = gap i j := by
  induction k generalizing i j with
  | zero => simp at hi hj; simp [leeDist, gap, hi, hj]
  | succ k ih =>
    rw [Nat.succ_mul] at hi hj
    have hh := ih (show i-half q ≤ k*half q by omega) (show j-half q ≤ k*half q by omega)
    rw [leeDist, Fin.sum_univ_succ]
    simp only [path, Fin.cons_zero, Fin.cons_succ]
    unfold leeDist at hh
    rw [hh, lee_nat (min_le_right _ _) (min_le_right _ _)]
    unfold gap; omega

theorem finite_iff :
    Encoder m q T t k r ↔ ∃ p : ℕ → Word q r, Shape m T p ∧ Prefix T t (k*half q) p := by
  constructor
  · rintro ⟨p, hs, hp⟩
    have h : ∃ c : ℕ → Word q r, Shape m T c ∧ ∀ i ≤ k*half q, p (path q k i) = c i := by
      rcases hs with rfl | ⟨c, hc, he⟩
      · exact ⟨fun i => p (path q k i), trivial, fun _ _ => rfl⟩
      · exact ⟨c, hc, fun i hi => by rw [he, wt_path hi]⟩
    obtain ⟨c, hc, he⟩ := h
    refine ⟨c, hc, fun i j hi hj hne => ?_⟩
    have hv := hp (path q k i) (path q k j) (by rwa [wt_path hi, wt_path hj])
    rwa [path_dist hi hj, he i hi, he j hj] at hv
  · rintro ⟨p, hs, hp⟩
    exact ⟨fun x => p (wt x), Or.inr ⟨p, hs, fun _ => rfl⟩, fun x y hne =>
      (hp _ _ (wt_bound x) (wt_bound y) hne).trans (Nat.add_le_add_right (wt_lip x y) _)⟩

theorem Chain.of_lt {p : ℕ → Word q r} (h : ∀ i j, i < j → i/T ≠ j/T →
    2*t+1 ≤ j-i + leeDist (p i) (p j)) : Chain T t p := by
  intro i j hne
  unfold gap
  rcases lt_trichotomy i j with hi|hi|hi
  · have := h i j hi hne; omega
  · subst i; contradiction
  · rw [dist_symm]
    have := h j i hi (Ne.symm hne); omega

omit [NeZero q] in
theorem Shape.reindex {p : ℕ → Word q r} (hs : Shape m T p)
    (f u v : ℕ → ℕ) (hu : ∀ i, f i % T = u (i%T)) (hv : ∀ i, f i / T = v (i/T)) :
    Shape m T (fun i => p (f i)) := by
  cases m with
  | wt => trivial
  | bin =>
    obtain ⟨b,rfl⟩ := hs
    exact ⟨b ∘ v, funext fun i => congrArg b (hv i)⟩
  | sep =>
    obtain ⟨a,b,e,c,d,rfl⟩ := hs
    exact ⟨a,b,e,c ∘ u,d ∘ v, by simp only [hu, hv, Function.comp_def]⟩

def block (T t : ℕ) := T * (2*t+1)
def cutoff (q T t r : ℕ) [NeZero q] :=
  Fintype.card (Fin (2*t+1) → Word q r) * block T t + 2*t

theorem matching {p : ℕ → Word q r} (hT : 0 < T) :
    ∃ A P : ℕ, T ∣ A ∧ T ∣ P ∧ 2*t < P ∧ A + P + 2*t ≤ cutoff q T t r ∧
      ∀ d ≤ 2*t, p (A + P + d) = p (A + d) := by
  let N := Fintype.card (Fin (2*t+1) → Word q r)
  let f : Fin (N+1) → Fin (2*t+1) → Word q r :=
    fun i j => p (i.val * block T t + j.val)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have h : ∃ a b : Fin (N+1), a < b ∧ f b = f a := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact ⟨x,y,hl,he.symm⟩
    · exact ⟨y,x,hl,he⟩
  obtain ⟨a,b,hab,hf⟩ := h
  change a.val < b.val at hab
  have hl : 2*t+1 ≤ block T t := by
    simpa [block] using Nat.mul_le_mul_right (2*t+1) hT
  have hu := Nat.mul_le_mul_right (block T t) (show b.val ≤ N by omega)
  have hd : T ∣ block T t := dvd_mul_right _ _
  have hsum : a.val*block T t + (b.val-a.val)*block T t = b.val*block T t := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hab.le]
  refine ⟨a.val*block T t, (b.val-a.val)*block T t, dvd_mul_of_dvd_right hd _,
    dvd_mul_of_dvd_right hd _, ?_, ?_, ?_⟩
  · exact hl.trans (by simpa using Nat.mul_le_mul_right (block T t) (show 1 ≤ b.val - a.val by omega))
  · rw [hsum]
    exact Nat.add_le_add_right hu _
  · intro d h
    rw [hsum]
    exact congrFun hf ⟨d, by omega⟩

theorem bin_change {i d : ℕ} (hT : 0 < T) :
    i/T ≠ (i+d)/T ↔ T ≤ i%T + d := by
  have he : (i+d)/T = i/T + (i%T+d)/T := by
    rw [show i+d = T*(i/T)+(i%T+d) by have := Nat.mod_add_div i T; omega,
      Nat.mul_add_div hT]
  rw [he]
  have : (i%T+d)/T < 1 ↔ i%T+d < 1*T := Nat.div_lt_iff_lt_mul hT
  simp only [one_mul] at this
  have hzero := Nat.zero_le ((i%T+d)/T)
  omega

theorem periodic_of_prefix (hT : 0 < T) {p : ℕ → Word q r}
    (hs : Shape m T p) (hp : Prefix T t (cutoff q T t r) p) :
    ∃ c : ℕ → Word q r, Shape m T c ∧ Chain T t c ∧
        ∃ P : ℕ, 0 < P ∧ ∀ i, c (i+P) = c i := by
  obtain ⟨A,P,ha,hP,hl,hu,he⟩ := matching (t := t) (p := p) hT
  have hpos : 0 < P := by omega
  let f (i : ℕ) := A + i%P
  have hf (i : ℕ) : f i % T = i%T := by
    obtain ⟨a,ha⟩ := ha
    unfold f
    rw [ha, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd i hP]
  refine ⟨fun i => p (f i), ?_, Chain.of_lt ?_, P, hpos,
    fun i => by simp only [f, Nat.add_mod_right]⟩
  · obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hP
    exact hs.reindex f id (fun j => a + j%b) hf (fun i => by
      dsimp [f]; rw [Nat.mul_add_div hT, Nat.mod_mul_right_div_self])
  · intro i j hij hne
    by_cases hd : j-i ≤ 2*t
    · let d := j-i
      have hey : j = i+d := by unfold d; omega
      have hx : i%P < P := Nat.mod_lt i hpos
      have heq : p (f j) = p (f i + d) := by
        rw [hey]
        unfold f
        rw [← Nat.mod_add_mod, Nat.add_assoc]
        by_cases h : i%P+d < P
        · rw [Nat.mod_eq_of_lt h]
        · rw [Nat.mod_eq_sub_mod (by omega : P ≤ i%P+d),
            Nat.mod_eq_of_lt (by omega : i%P+d-P < P)]
          exact (he (i%P+d-P) (by omega)).symm.trans (by congr 1; omega)
      have hc : f i / T ≠ (f i+d) / T := by
        rw [bin_change hT, hf]
        exact (bin_change hT).mp (by rwa [← hey])
      have h := hp (f i) (f i+d) (by unfold f; omega) (by unfold f; omega) hc
      rw [heq]
      simpa [gap, d] using h
    · omega

theorem periodic_iff (hT : 0 < T) :
    Feasible m q T t r ↔ ∃ p : ℕ → Word q r, Shape m T p ∧ Chain T t p ∧
        ∃ P : ℕ, 0 < P ∧ ∀ i, p (i+P) = p i := by
  constructor
  · rintro ⟨p,hs,hp⟩
    exact periodic_of_prefix hT hs (fun i j _ _ => hp i j)
  · rintro ⟨p,hs,hp,_⟩
    exact ⟨p,hs,hp⟩

omit [NeZero q] in
theorem shape_bin (b : ℕ → Word q r) : Shape m T (fun i => b (i/T)) := by
  cases m with
  | wt => trivial
  | bin => exact ⟨b,rfl⟩
  | sep =>
    refine ⟨0,r,(Nat.zero_add r).symm,fun _ => Fin.elim0,b,?_⟩
    funext i j
    have he : Fin.cast (Nat.zero_add r).symm j = Fin.natAdd 0 j := by ext; simp
    rw [he, Fin.append_right]

theorem bin_gap {i j : ℕ} (hT : 0 < T) (hij : i < j) :
    j/T - i/T ≤ j-i := by
  have hi := Nat.mod_add_div i T
  have hj := Nat.mod_add_div j T
  have hh := Nat.mod_lt i hT
  by_cases hb : i/T < j/T
  · have hm := Nat.mul_le_mul_left T (show i/T+1+(j/T-i/T-1) ≤ j/T by omega)
    rw [Nat.mul_add, Nat.mul_succ] at hm
    have hn := Nat.mul_le_mul_right (j/T-i/T-1) hT
    rw [Nat.one_mul] at hn
    omega
  · omega

theorem feasible_exists (hq : 2 ≤ q) (hT : 0 < T) :
    ∃ r, Feasible m q T t r := by
  let D := 2*t+1
  have hd : 0 < D := by unfold D; omega
  let b (i : ℕ) := path q (D*D) (D * (i%D))
  have hb (i : ℕ) : D * (i%D) ≤ D*D * half q := by
    exact (Nat.mul_le_mul_left D (Nat.mod_lt i hd).le).trans
      (by simpa using Nat.mul_le_mul_left (D*D) (show 1 ≤ half q by unfold half; omega))
  refine ⟨D*D, fun i => b (i/T), shape_bin b, Chain.of_lt ?_⟩
  intro i j hij hne
  have hl := (show i/T ≤ j/T from Nat.div_le_div_right hij.le).lt_of_ne hne
  unfold b
  rw [path_dist (hb _) (hb _)]
  change D ≤ _
  by_cases he : i/T % D = j/T % D
  · have h : Nat.ModEq D (i/T) (j/T) := he
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hl) h.dvd').trans
      ((bin_gap hT hij).trans (Nat.le_add_right _ _))
  · unfold gap
    rcases lt_or_gt_of_ne he with h|h
    · have hm := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hm
      omega
    · have hm := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hm
      omega

theorem red_spec (hq : 2 ≤ q) (hT : 0 < T) :
    IsLeast {r | Feasible m q T t r} (red m q T t) :=
  ⟨Nat.sInf_mem (feasible_exists hq hT), fun _ h => Nat.sInf_le h⟩

theorem red_le (h : Feasible m q T t r) : red m q T t ≤ r :=
  Nat.sInf_le (s := {r | Feasible m q T t r}) h

theorem stabilizes (hq : 2 ≤ q) (hT : 0 < T) :
    ∃ K, ∀ k ≥ K, finiteMin m q T t k = red m q T t := by
  let R := red m q T t
  let K := ∑ r ∈ range R, cutoff q T t r
  refine ⟨K, fun k hk => ?_⟩
  have hR : Encoder m q T t k R := by
    obtain ⟨p,hs,hp⟩ := (red_spec (m := m) (t := t) hq hT).1
    exact finite_iff.mpr ⟨p,hs,fun i j _ _ => hp i j⟩
  let r := finiteMin m q T t k
  have hr : Encoder m q T t k r := Nat.sInf_mem
    (show {n | Encoder m q T t k n}.Nonempty from ⟨R,hR⟩)
  refine le_antisymm (Nat.sInf_le (s := {n | Encoder m q T t k n}) hR) ?_
  by_contra! hl
  have hu : cutoff q T t r ≤ K := single_le_sum (f := fun l => cutoff q T t l)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hl)
  have hm : k ≤ k * half q := by
    simpa using Nat.mul_le_mul_left k (show 1 ≤ half q by unfold half; omega)
  have hn := hu.trans (hk.trans hm)
  obtain ⟨p,hs,hp⟩ := finite_iff.mp hr
  exact hl.not_ge (red_le ((periodic_iff hT).mpr (periodic_of_prefix hT hs
    (fun i j hi hj => hp i j (hi.trans hn) (hj.trans hn)))))

end InfoTheory.PaperProofs.LeeWeightFCLC
