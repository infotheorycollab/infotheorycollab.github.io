module
public import Mathlib.Topology.Order.Monotone
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Rows
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-! Discrete full-Doppler minimax and the weighted upper half of the moment comparison. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar
open scoped ComplexConjugate

structure Family (K N : ℕ) where
  s : Fin K → Fin N → ℂ
  unit : ∀ k n, ‖s k n‖ = 1
  distinct : Function.Injective s

variable {K N Z L : ℕ} [NeZero N]

def flat (K N : ℕ) [NeZero K] [NeZero N] : Family K N where
  s k _ := ZMod.stdAddChar (ZMod.finEquiv K k)
  unit k n := by simp [ZMod.stdAddChar_apply]
  distinct := by
    intro k k' h
    exact (ZMod.finEquiv K).injective (ZMod.injective_stdAddChar (congrFun h 0))

def sidelobes (F : Family K N) (Z : ℕ) : Set ℝ :=
  insert 0 {a | ∃ (i j : Fin K) (t : ℤ) (v : ZMod N), t.natAbs < Z ∧
    ¬ (i = j ∧ t = 0 ∧ v = 0) ∧ a = ‖row (F.s i) (F.s j) t v‖}

def peak (F : Family K N) (Z : ℕ) := sSup (sidelobes F Z)

def theta (K N Z : ℕ) [NeZero N] := ⨅ F : Family K N, peak F Z

theorem row_le (F : Family K N) (i j : Fin K) (t : ℤ) (v : ZMod N) :
    ‖row (F.s i) (F.s j) t v‖ ≤ (N : ℝ) := by
  unfold row sample
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj, F.unit, ZMod.stdAddChar_apply, Circle.norm_coe,
    mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp

theorem bounded (F : Family K N) (Z : ℕ) : BddAbove (sidelobes F Z) := by
  refine ⟨N, ?_⟩
  rintro x (rfl | ⟨i, j, t, v, _, _, rfl⟩)
  · exact Nat.cast_nonneg N
  · exact row_le F i j t v

theorem peak_nonneg (F : Family K N) (Z : ℕ) : 0 ≤ peak F Z := by
  exact le_csSup (bounded F Z) (Set.mem_insert 0 _)

theorem off_le (F : Family K N) (i j : Fin K) (t : ℤ) (v : ZMod N)
    (h : t.natAbs < Z) (hne : ¬ (i = j ∧ t = 0 ∧ v = 0)) :
    ‖row (F.s i) (F.s j) t v‖ ≤ peak F Z := by
  exact le_csSup (bounded F Z) (Set.mem_insert_of_mem _ ⟨i, j, t, v, h, hne, rfl⟩)

theorem minimax_floor [NeZero K] (hz : 1 ≤ Z) (h : 2 ≤ K ∨ 2 ≤ Z) :
    Real.sqrt (if K = 1 then (N : ℝ) - 1 else (N : ℝ)) ≤ theta K N Z := by
  let : Nonempty (Family K N) := ⟨flat K N⟩
  apply le_ciInf
  intro F
  rw [Real.sqrt_le_iff]
  refine ⟨peak_nonneg F Z, ?_⟩
  split_ifs with hk
  · have hz' : 2 ≤ Z := by omega
    have hf := floor_sq (F.unit 0) (F.unit 0) 1
      (fun v => off_le (Z := Z) F 0 0 1 v (by omega) (by simp))
    simpa [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N))] using hf
  · have hK : K ≠ 0 := NeZero.ne K
    let j : Fin K := ⟨1, by omega⟩
    have hj : (0 : Fin K) ≠ j := by simp [j, Fin.ext_iff]
    simpa using floor_sq (F.unit 0) (F.unit j) 0
      (fun v => off_le (Z := Z) F 0 j 0 v (by omega) (by simp [hj]))

def overlap (N : ℕ) (a b : Fin L) := N - ((a.val : ℤ) - b.val).natAbs

def weighted (w : Fin L → ℝ) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ a, ∑ b, w a * w b * f (overlap N a b)

def squares (w : Fin L → ℝ) := ∑ a, w a ^ 2

def rowMoment (F : Family K N) (r : ℕ) (i j : Fin K) (a b : Fin L) :=
  ∑ v, ‖row (F.s i) (F.s j) ((a.val : ℤ) - b.val) v‖ ^ (2*r)

theorem pair_upper (F : Family K N) (hl : L ≤ Z ∨ Z = N)
    {r : ℕ} (hr : 1 ≤ r) (i j : Fin K) (a b : Fin L) :
    rowMoment F r i j a b ≤
    peak F Z ^ (2*r-2) * (N * (overlap N a b : ℝ)) +
      if i = j ∧ a = b then (N : ℝ) ^ (2*r) - peak F Z ^ (2*r-2) * N ^ 2 else 0 := by
  let t := (a.val : ℤ) - b.val
  by_cases hd : i = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := hd
    have hp : 2*r ≠ 0 := by omega
    simp [rowMoment, overlap, spike (F.unit i), apply_ite (fun z : ℂ => ‖z‖), ite_pow, hp]
    ring_nf
    exact le_rfl
  rw [ite_eq_right hd, add_zero]
  by_cases h : t.natAbs < Z
  · exact upgrade (F.unit i) (F.unit j) t (fun v => off_le F i j t v h
      (fun ⟨he, ht, _⟩ => hd ⟨he, Fin.ext (by unfold t at ht; omega)⟩)) hr
  have he : N - t.natAbs = 0 := by
    unfold t at *
    omega
  exact upgrade (F.unit i) (F.unit j) t (fun v => by
    unfold row sample
    have : IsEmpty (Fin (N - t.natAbs)) := by rw [he]; infer_instance
    simpa using peak_nonneg F Z) hr

def total (F : Family K N) (r : ℕ) (w : Fin L → ℝ) :=
  ∑ a, ∑ b, w a * w b * ∑ i, ∑ j, rowMoment F r i j a b

theorem sum_with_diagonal (A : Fin K → Fin K → Fin L → Fin L → ℝ)
    {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a) (N : ℕ) (x y : ℝ)
    (hu : ∀ i j a b, A i j a b ≤
      x * (overlap N a b : ℝ) + if i = j ∧ a = b then y else 0) :
    (∑ a, ∑ b, w a * w b * ∑ i, ∑ j, A i j a b) ≤
      (K : ℝ)^2 * x * weighted w N (fun n => n) + K * y * squares w := by
  have hs (a b : Fin L) :
      (∑ i, ∑ j, A i j a b) ≤
      K ^ 2 * (x * (overlap N a b : ℝ)) + if a = b then (K : ℝ) * y else 0 := by
    apply (sum_le_sum fun i _ => sum_le_sum fun j _ => hu i j a b).trans
    by_cases h : a = b <;> simp [h, sum_add_distrib] <;> ring_nf <;> exact le_rfl
  calc
    _ ≤ ∑ a, ∑ b, w a * w b *
        ((K : ℝ) ^ 2 * (x * (overlap N a b : ℝ)) +
        if a = b then (K : ℝ) * y else 0) := by
      exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hs a b) (mul_nonneg (hw a) (hw b))
    _ = (K : ℝ)^2 * x * weighted w N (fun n => n) + K * y * squares w := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
        ite_true, weighted, squares, mul_sum]
      congr 1
      · exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      · exact sum_congr rfl fun a _ => by ring

theorem total_upper (F : Family K N) (hl : L ≤ Z ∨ Z = N)
    {r : ℕ} (hr : 1 ≤ r) {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a) :
    total F r w ≤ K * (peak F Z ^ (2*r-2) * N *
      (K * weighted w N (fun n => n) - N * squares w) + (N : ℝ) ^ (2*r) * squares w) := by
  apply le_trans (sum_with_diagonal (rowMoment F r) hw N
    (peak F Z ^ (2*r-2) * N) ((N : ℝ) ^ (2*r) - peak F Z ^ (2*r-2) * N ^ 2)
    (fun i j a b => by simpa only [mul_assoc] using pair_upper F hl hr i j a b))
  exact le_of_eq (by ring)

theorem minimax_pow [NeZero K] (Z r : ℕ) {c : ℝ}
    (h : ∀ F : Family K N, c ≤ peak F Z ^ r) : c ≤ theta K N Z ^ r := by
  let S := Set.range (fun F : Family K N => peak F Z)
  have hs : S.Nonempty := ⟨_, flat K N, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨F, rfl⟩
    exact peak_nonneg F Z
  have hc : IsClosed {x : ℝ | c ≤ x ^ r} := isClosed_le continuous_const (continuous_id.pow r)
  have ht : S ⊆ {x : ℝ | c ≤ x ^ r} := by
    rintro _ ⟨F, rfl⟩
    exact h F
  exact closure_minimal ht hc (csInf_mem_closure hs hb)

theorem compare [NeZero K] (hl : L ≤ Z ∨ Z = N)
    {r : ℕ} (hr : 1 ≤ r) {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hd : 0 < K * weighted w N (fun n => n) - N * squares w) (P : ℕ → ℝ)
    (lower : ∀ F : Family K N, (K : ℝ)^2 * N * weighted w N P ≤ total F r w) :
    (K * weighted w N P - (N : ℝ)^(2*r-1) * squares w) /
      (K * weighted w N (fun n => n) - N * squares w) ≤ theta K N Z ^ (2*r-2) := by
  apply minimax_pow
  intro F
  have hu := (lower F).trans (total_upper F hl hr hw)
  have hp : (N : ℝ)^(2*r) = N * (N : ℝ)^(2*r-1) := by
    rw [← pow_succ', show 2*r-1+1 = 2*r by omega]
  rw [hp] at hu
  have hk : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply (div_le_iff₀ hd).mpr
  apply le_of_mul_le_mul_left _ (mul_pos hk hn)
  linarith only [hu]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
