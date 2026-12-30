module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Dirichlet
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Shifts

/-! Oversampled and continuous Doppler. Frequencies are points z on the
unit circle, representing exp(2πiν). Only delay zero self-pairs are removed.
An arbitrary Doppler domain containing an adequate grid is enough. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar
open scoped ComplexConjugate

variable {K N L Z Q r : ℕ} [NeZero N] [NeZero Q]

def atPhase (x y : Fin N → ℂ) (t : ℤ) (z : Circle) :=
  ∑ i : Fin (N - t.natAbs), x (left (N := N) t i) * conj (y (right (N := N) t i)) *
      conj ((z : ℂ) ^ (left (N := N) t i).val)

def domain (Q : ℕ) [NeZero Q] : Set Circle := Set.range (ZMod.toCircle (N := Q))

def levels (F : Family K N) (Z : ℕ) (D : Set Circle) : Set ℝ :=
  insert 0 {a | ∃ (i j : Fin K) (t : ℤ) (z : Circle), t.natAbs < Z ∧
    ¬ (i = j ∧ t = 0) ∧ z ∈ D ∧ a = ‖atPhase (F.s i) (F.s j) t z‖}

def dopplerPeak (F : Family K N) (Z : ℕ) (D : Set Circle) := sSup (levels F Z D)

def dopplerTheta (K N Z : ℕ) (D : Set Circle) :=
  ⨅ F : Family K N, dopplerPeak F Z D

variable {D : Set Circle}

omit [NeZero N] in
theorem levels_bounded (F : Family K N) (Z : ℕ) (D : Set Circle) :
    BddAbove (levels F Z D) := by
  refine ⟨N, ?_⟩
  rintro a (rfl | ⟨i,j,t,z,_,_,_,rfl⟩)
  · exact Nat.cast_nonneg _
  · unfold atPhase
    refine (norm_sum_le _ _).trans ?_
    simp [F.unit]

omit [NeZero N] in
theorem doppler_nonneg (F : Family K N) (Z : ℕ) (D : Set Circle) : 0 ≤ dopplerPeak F Z D :=
  le_csSup (levels_bounded _ _ _) (Set.mem_insert 0 _)

omit [NeZero N] in
theorem grid_agrees (x y : Fin N → ℂ) (t : ℤ) (v : ZMod Q) :
    gridRow x y t v = atPhase x y t (ZMod.toCircle v) := by
  simp only [gridRow, sample, atPhase, AddChar.map_neg_eq_conj, ← nsmul_eq_mul,
    map_nsmul_eq_pow, ZMod.stdAddChar_apply]

omit [NeZero N] in
theorem main_row (F : Family K N) (i : Fin K) (v : ZMod Q) :
    ‖gridRow (F.s i) (F.s i) 0 v‖ = ‖dirichlet N (ZMod.toCircle v)‖ := by
  rw [grid_agrees, ← Complex.norm_conj (dirichlet N _)]
  unfold atPhase dirichlet
  rw [map_sum]
  congr 1
  refine Fintype.sum_equiv (finCongr (by simp : N - (0 : ℤ).natAbs = N)) _ _ ?_
  intro j
  have he : right (N := N) 0 j = left (N := N) 0 j := rfl
  rw [he, Complex.mul_conj', F.unit]
  simp [left]

omit [NeZero N] in
theorem moment_off (F : Family K N) (i j : Fin K) (t : ℤ) (hN : N ≤ Q)
    (hD : domain Q ⊆ D) (hr : 1 ≤ r) (ht : t.natAbs < Z ∨ N ≤ t.natAbs)
    (hne : ¬ (i = j ∧ t = 0)) :
    ∑ v : ZMod Q, ‖gridRow (F.s i) (F.s j) t v‖^(2*r) ≤
      dopplerPeak F Z D ^ (2*r-2) * (Q * ((N - t.natAbs : ℕ) : ℝ)) := by
  have hb (v : ZMod Q) : ‖gridRow (F.s i) (F.s j) t v‖ ≤ dopplerPeak F Z D := by
    rcases ht with ht|ht
    · rw [grid_agrees]
      exact le_csSup (levels_bounded _ _ _) (Set.mem_insert_of_mem _
        ⟨i,j,t,_,ht,hne,hD ⟨v,rfl⟩,rfl⟩)
    · have : IsEmpty (Fin (N - t.natAbs)) := by rw [Nat.sub_eq_zero_of_le ht]; infer_instance
      simpa [gridRow, sample] using doppler_nonneg F Z D
  have hp : Function.Injective
      (fun i : Fin (N - t.natAbs) => ((left (N := N) t i).val : ZMod Q)) := by
    intro i j he
    have he' := congrArg ZMod.val he
    dsimp only at he'
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (left (N := N) t i).isLt hN),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (left (N := N) t j).isLt hN)] at he'
    exact Fin.ext (Nat.add_right_cancel he')
  have he : ∑ v : ZMod Q, ‖gridRow (F.s i) (F.s j) t v‖^2 =
      Q * ((N - t.natAbs : ℕ) : ℝ) := by
    unfold gridRow
    rw [energy hp _ (fun _ => by simp [F.unit]), Fintype.card_fin]
  rw [← he, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb v) (2*r-2))
    (sq_nonneg ‖gridRow (F.s i) (F.s j) t v‖)
  rwa [← pow_add, show 2*r-2+2 = 2*r by omega] at hu

theorem doppler_converse [NeZero K] (hr : 1 ≤ r) (hl : L ≤ Z ∨ Z = N)
    (hq : r * (N - 1) < Q) (hD : domain Q ⊆ D)
    {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hd : 0 < K * weighted w N (fun n => n) - N * squares w) :
    (K * weighted w N (P r) - coefficient N (2*r) (r*((N : ℤ)-1)) * squares w) /
      (K * weighted w N (fun n => n) - N * squares w) ≤
    dopplerTheta K N Z D ^ (2*r-2) := by
  let E := Set.range (fun F : Family K N => dopplerPeak F Z D)
  have hs : E.Nonempty := ⟨_, flat K N, rfl⟩
  have hb : BddBelow E := by
    refine ⟨0, ?_⟩
    rintro _ ⟨F, rfl⟩
    exact doppler_nonneg F Z D
  let C := coefficient N (2*r) (r*((N : ℤ)-1))
  let c := (K * weighted w N (P r) - C * squares w) /
      (K * weighted w N (fun n => n) - N * squares w)
  have hc : IsClosed {x : ℝ | c ≤ x ^ (2*r-2)} :=
    isClosed_le continuous_const (continuous_id.pow _)
  suffices E ⊆ {x : ℝ | c ≤ x ^ (2*r-2)} from closure_minimal this hc (csInf_mem_closure hs hb)
  rintro _ ⟨F, rfl⟩
  let A := fun (i j : Fin K) (a b : Fin L) => ∑ v : ZMod Q,
    ‖gridRow (F.s i) (F.s j) ((a.val : ℤ) - b.val) v‖ ^ (2*r)
  let x := dopplerPeak F Z D ^ (2*r-2)
  have hN : N ≤ Q := by
    have := Nat.mul_le_mul_right (N-1) hr
    omega
  have hu (i j : Fin K) (a b : Fin L) :
      A i j a b ≤ x * Q * (overlap N a b : ℝ) +
      if i = j ∧ a = b then Q * C - x * Q * N else 0 := by
    by_cases he : i = j ∧ a = b
    · obtain ⟨rfl,rfl⟩ := he
      simp only [A, overlap, sub_self, main_row, Int.natAbs_zero, Nat.sub_zero,
        and_self, ite_true, sampled_moment r hq, C]
      exact le_of_eq (by ring)
    · rw [ite_eq_right he, add_zero, mul_assoc]
      exact moment_off F i j _ hN hD hr (by omega) fun ⟨h₁,h₂⟩ =>
        he ⟨h₁, Fin.ext (by omega)⟩
  have ht := (grid_lower (Q := Q) F r hw).trans
    (sum_with_diagonal A hw N (x * Q) (Q * C - x * Q * N) hu)
  change c ≤ x
  apply (div_le_iff₀ hd).mpr
  have hk : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hq' : 0 < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  apply le_of_mul_le_mul_left _ (mul_pos hk hq')
  linarith only [ht]

def S (w : Fin L → ℝ) (N p : ℕ) := weighted w N (fun n => (n : ℝ)^p)

theorem oversampled_quartic [NeZero K] (hl : L ≤ Z ∨ Z = N)
    (hq : 2 * N ≤ Q) (hD : domain Q ⊆ D)
    {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hd : 0 < K * S w N 1 - N * squares w) :
    (K * (2 * S w N 2 - S w N 1) - ((2*(N : ℝ)^3+N)/3) * squares w) /
      (K * S w N 1 - N * squares w) ≤ dopplerTheta K N Z D ^ 2 := by
  have h₁ : S w N 1 = weighted w N (fun n => n) := by simp [S]
  have h₂ : weighted w N (P 2) = 2 * S w N 2 - S w N 1 := by
    simp only [S, weighted, P_two, pow_one, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [h₁] at hd
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  have h := doppler_converse (r := 2) (by decide) hl (by omega : 2*(N-1) < Q) hD hw hd
  rw [h₂] at h
  norm_num [fourth_count, h₁] at h ⊢
  exact h

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
