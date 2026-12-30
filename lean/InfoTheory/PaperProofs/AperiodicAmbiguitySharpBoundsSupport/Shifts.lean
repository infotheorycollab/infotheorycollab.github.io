module
public import Mathlib.Tactic.LinearCombination
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Frame

/-! Shift vectors. Modulate at the absolute position, changing each vector by
a scalar of norm one. Use one zero guard coordinate for convenient indexing. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar
open scoped ComplexConjugate

variable {K N L Z Q : ℕ} [NeZero N] [NeZero Q]

def shifted (F : Family K N) (a : Fin L) (i : Fin K) (v : ZMod Q) (n : Fin (L+N)) : ℂ :=
  if h : a.val ≤ n.val ∧ n.val < a.val + N then
    F.s i ⟨n.val - a.val, by omega⟩ * ZMod.stdAddChar ((n.val : ZMod Q) * v)
  else 0

def posn (N : ℕ) (a b : Fin L) (x : Fin (overlap N a b)) : Fin (L+N) :=
  ⟨a.val + (left (N := N) ((a.val : ℤ) - b.val) x).val, by omega⟩

omit [NeZero N] in
theorem posn_inj (a b : Fin L) : Function.Injective (posn N a b) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [posn, left] at he
  exact Fin.ext (by omega)

omit [NeZero N] in
theorem shifted_at (F : Family K N) (a : Fin L) (i : Fin K) (v : ZMod Q)
    (n : Fin (L+N)) (j : Fin N) (h : n.val = a.val + j.val) :
    shifted F a i v n = F.s i j * ZMod.stdAddChar ((n.val : ZMod Q) * v) := by
  rw [shifted, dite_eq_left (by omega)]
  congr 2
  exact Fin.ext (by simp [h])

omit [NeZero N] in
theorem posn_right (a b : Fin L) (x : Fin (overlap N a b)) :
    (posn N a b x).val = b.val + (right (N := N) ((a.val : ℤ) - b.val) x).val := by
  have h := align (N := N) ((a.val : ℤ) - b.val) x
  simp only [posn]
  omega

theorem bin (i : Fin N) : ZMod.finEquiv N i = (i.val : ZMod N) := by
  cases N with
  | zero => exact (Fin.elim0 i)
  | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n+1) i)).symm

def gridRow (x y : Fin N → ℂ) (t : ℤ) : ZMod Q → ℂ :=
  sample (fun i : Fin (N - t.natAbs) => ((left (N := N) t i).val : ZMod Q))
    (fun i => x (left (N := N) t i) * conj (y (right (N := N) t i)))

def gridTotal (Q : ℕ) [NeZero Q] (F : Family K N) (r : ℕ) (w : Fin L → ℝ) :=
  ∑ a, ∑ b, w a * w b * ∑ i, ∑ j, ∑ v : ZMod Q,
    ‖gridRow (F.s i) (F.s j) ((a.val : ℤ) - b.val) v‖ ^ (2*r)

omit [NeZero N] in
theorem gram (F : Family K N) (a b : Fin L) (i j : Fin K) (v z : ZMod Q) :
    ‖dot (shifted F a i v) (shifted F b j z)‖ =
      ‖gridRow (F.s i) (F.s j) ((a.val : ℤ) - b.val) (z-v)‖ := by
  let t := (a.val : ℤ) - b.val
  let c := ZMod.stdAddChar (-((a.val : ZMod Q) * (z-v)))
  have hc : ‖c‖ = 1 := by simp [c, ZMod.stdAddChar_apply]
  conv_rhs => rw [← one_mul ‖_‖, ← hc, ← norm_mul]
  apply congrArg (fun x : ℂ => ‖x‖)
  symm
  unfold gridRow sample dot
  rw [mul_sum]
  refine Fintype.sum_of_injective (posn N a b) (posn_inj a b) _ _ ?_ ?_
  · intro n hn
    unfold shifted
    split_ifs with ha hb <;> simp
    let p : Fin N := ⟨n.val - a.val, by omega⟩
    let q : Fin N := ⟨n.val - b.val, by omega⟩
    obtain ⟨x, hx, _⟩ := cover t p q (by simp only [t, p, q]; omega)
    exfalso
    apply hn
    refine ⟨x, Fin.ext ?_⟩
    change a.val + (left (N := N) t x).val = n.val
    rw [hx]
    simp only [p]
    omega
  · intro x
    dsimp only
    rw [shifted_at F a i v _ (left (N := N) t x) rfl,
      shifted_at F b j z _ _ (posn_right a b x), map_mul (starRingEnd ℂ),
      ← AddChar.map_neg_eq_conj]
    have h : (posn N a b x).val = a.val + (left (N := N) t x).val := rfl
    rw [h, Nat.cast_add]
    unfold c
    have eq (A B : ZMod Q) : ZMod.stdAddChar (-(A * (z-v))) * ZMod.stdAddChar (-(B * (z-v))) =
        ZMod.stdAddChar ((A+B)*v) * ZMod.stdAddChar (-((A+B)*z)) := by
      rw [← map_add_eq_mul, ← map_add_eq_mul]
      congr 1
      ring
    dsimp [t]
    linear_combination (F.s i (left (N := N) ((a.val : ℤ) - b.val) x) *
      conj (F.s j (right (N := N) ((a.val : ℤ) - b.val) x))) *
      eq a.val (left (N := N) ((a.val : ℤ) - b.val) x).val

theorem grid (f : Fin L → Fin L → Fin K → Fin K → ZMod N → ℝ) :
    (∑ x : Fin L × Fin K × ZMod N, ∑ y : Fin L × Fin K × ZMod N,
      f x.1 y.1 x.2.1 y.2.1 (y.2.2 - x.2.2)) =
    N * ∑ a, ∑ b, ∑ i, ∑ j, ∑ v, f a b i j v := by
  have ht (a b : Fin L) (i j : Fin K) (v : ZMod N) :
      (∑ z, f a b i j (z-v)) = ∑ z, f a b i j z :=
    Fintype.sum_equiv (Equiv.subRight v) _ _ fun _ => rfl
  simp only [Fintype.sum_prod_type, ht, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

omit [NeZero N] in
theorem grid_lower (F : Family K N) (r : ℕ) {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (K : ℝ)^2 * Q * weighted w N (P r) ≤ gridTotal Q F r w := by
  let u := fun x : Fin L × Fin K × ZMod Q => shifted F x.1 x.2.1 x.2.2
  have hf := frame_lower r u (fun x => w x.1) (fun x => hw x.1)
    (fun x y => overlap N x.1 y.1) (by
      rintro ⟨a,i,v⟩ ⟨b,j,z⟩
      refine ⟨posn N a b, posn_inj a b, ?_, ?_⟩
      · intro x
        dsimp only [u]
        rw [shifted_at F a i v _ (left (N := N) ((a.val : ℤ) - b.val) x) rfl]
        simp [F.unit, ZMod.stdAddChar_apply]
      · intro x
        dsimp only [u]
        rw [shifted_at F b j z _ _ (posn_right a b x)]
        simp [F.unit, ZMod.stdAddChar_apply])
  simp only [u, gram] at hf
  have h₁ := grid (K := K) (N := Q)
    (fun a b _ _ _ => w a * w b * P r (overlap N a b))
  have h₂ := grid (K := K) (N := Q)
    (fun a b i j v => w a * w b * ‖gridRow (F.s i) (F.s j) ((a.val : ℤ) - b.val) v‖ ^ (2*r))
  rw [h₁, h₂] at hf
  simp only [sum_const, card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at hf
  have hn : 0 < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  apply le_of_mul_le_mul_left _ hn
  convert hf using 1
  · unfold weighted
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  · simp only [gridTotal, mul_sum]

theorem total_lower (F : Family K N) (r : ℕ) {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (K : ℝ)^2 * N * weighted w N (P r) ≤ total F r w := by
  simpa only [total, rowMoment, row, bin, gridTotal, gridRow] using
    (grid_lower (Q := N) F r hw)

/-- The finite aperiodic inequality (Fr-aper). The two summations in P count
ordered pairs of words with the same multiset, hence each contributes μ(I)^2. -/
theorem finite_aperiodic [NeZero K] (hl : L ≤ Z ∨ Z = N)
    {r : ℕ} (hr : 2 ≤ r) {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hd : 0 < K * weighted w N (fun n => n) - N * squares w) :
    (K * weighted w N (P r) - (N : ℝ)^(2*r-1) * squares w) /
      (K * weighted w N (fun n => n) - N * squares w) ≤ theta K N Z ^ (2*r-2) :=
  compare hl (by omega) hw hd (P r) (fun F => total_lower F r hw)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
