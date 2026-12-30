module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Diagonals
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Parseval

/-! Double Schur--Horn bound and strict comparison of the converse energies. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
open Finset
open scoped Classical
variable {K N L Z : ℕ} [NeZero N] {w : Fin L → ℝ}

def optimum (K : ℕ) (w : Fin L → ℝ) (v : ZMod N) :=
  Phi (colNorm K w v) (rwNorm (K := K) N w)

def lower (K N : ℕ) [NeZero N] (w : Fin L → ℝ) :=
  (K:ℝ)^2*N^2 * weighted w N (fun m => m^2) +
    ∑ v ∈ (univ : Finset (ZMod N)).erase 0, optimum K w v

def result (K N : ℕ) [NeZero N] (w : Fin L → ℝ) :=
  (lower K N w - K * (N:ℝ)^5 * squares w) / (K * (N:ℝ)^2 * denominator K N w)

def incomparable (K : ℕ) (w : Fin L → ℝ) (v : ZMod N) :=
  let d := colNorm K w v
  let g := rwNorm (K := K) N w
  ¬rankSum d ≤ rankSum g ∧ ¬rankSum g ≤ rankSum d

theorem energy_lower (F : Family K N) (hw : ∀ a, 0 ≤ w a) :
    lower K N w ≤ N * total F 2 w := by
  rw [← sum_power F hw,← add_sum_erase _ _ (mem_univ (0 : ZMod N)),zero_power F hw,lower]
  exact add_le_add le_rfl (sum_le_sum fun v _ => (prescribed F hw v).2.2)

variable [NeZero K]

theorem schur_bound (hw : ∀ a, 0 ≤ w a) (hl : L ≤ Z ∨ Z = N)
    (hd : 0 < denominator K N w) :
    result K N w ≤ theta K N Z ^ 2 := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply minimax_pow
  intro F
  have hh := (energy_lower F hw).trans (mul_le_mul_of_nonneg_left
    (total_upper F hl (by decide : 1 ≤ 2) hw) hn.le)
  norm_num at hh
  rw [result,div_le_iff₀ (by positivity)]
  unfold denominator
  linarith

omit [NeZero N] [NeZero K] in
theorem data_nonnegative (hw : ∀ a, 0 ≤ w a) (v : ZMod N) :
    (∀ p, 0 ≤ colNorm K w v p) ∧ (∀ x : Bundle K L, 0 ≤ rwNorm N w x) := by
  constructor
  · intro p
    unfold colNorm share
    split
    · apply mul_nonneg (by positivity)
      exact sum_nonneg fun a _ => by split <;> simp [hw]
    exact le_rfl
  exact fun x => mul_nonneg (by positivity) (hw x.1)

theorem compares (hw : ∀ a, 0 ≤ w a) (v : ZMod N) :
    let e := max (∑ p, colNorm K w v p^2) (K * (N:ℝ)^4 * squares w)
    e ≤ optimum K w v ∧ (incomparable K w v → e < optimum K w v) := by
  obtain ⟨hd,hg⟩ := data_nonnegative (K := K) hw v
  obtain ⟨he,ht,_⟩ := prescribed (flat K N) hw v
  dsimp only
  rw [← row_square]
  exact ⟨max_le (phi_left he hd ht) (phi_right he hg),fun h =>
    phi_strict he hd hg ht h.1 h.2⟩

theorem diagonal_sum (K N : ℕ) [NeZero N] (w : Fin L → ℝ) :
    (K:ℝ)^2*N^2 * weighted w N (fun m => m^2) +
      (∑ v ∈ (univ : Finset (ZMod N)).erase 0, ∑ p, colNorm K w v p^2) =
      (K:ℝ)^2*N^2 * weighted w N (P 2) := by
  have he := col_square K N w
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod N)),col_zero] at he
  have ht : weighted w N (P 2) = 2 * weighted w N (fun m => m^2) - weighted w N (fun m => m) := by
    simp only [weighted,P_two,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [ht]
  linarith

theorem gram_sum (K N : ℕ) [NeZero N] (w : Fin L → ℝ) :
    (K:ℝ)^2*N^2 * weighted w N (fun m => m^2) +
      (∑ _v ∈ (univ : Finset (ZMod N)).erase 0, K*(N:ℝ)^4*squares w) =
      K*(N:ℝ)^5*squares w + K*(N:ℝ)^2*numerator K N w := by
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,
    Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N)),Nat.cast_one,numerator]
  ring

def quartic (K N : ℕ) (w : Fin L → ℝ) :=
  (K * weighted w N (P 2) - (N:ℝ)^3 * squares w)/denominator K N w

theorem dominance (hw : ∀ a, 0 ≤ w a) (hd : 0 < denominator K N w) :
    let B := max (quartic K N w) (numerator K N w / denominator K N w)
    B ≤ result K N w ∧ ((∃ v : ZMod N, v ≠ 0 ∧ incomparable K w v) → B < result K N w) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let C := (K:ℝ)*N^2
  have hc : 0 < C := by unfold C;positivity
  let c := fun v : ZMod N => ∑ p, colNorm K w v p^2
  let g := fun _ : ZMod N => K*(N:ℝ)^4*squares w
  let S := (univ : Finset (ZMod N)).erase 0
  have hh (v) : max (c v) (g v) ≤ optimum K w v := (compares hw v).1
  have h1 : ∑ v ∈ S, c v ≤ ∑ v ∈ S, optimum K w v :=
    sum_le_sum fun v _ => le_trans (le_max_left _ _) (hh v)
  have h2 : ∑ v ∈ S, g v ≤ ∑ v ∈ S, optimum K w v :=
    sum_le_sum fun v _ => le_trans (le_max_right _ _) (hh v)
  have he := diagonal_sum K N w
  have hf := gram_sum K N w
  have hb : quartic K N w =
      (C * (K * weighted w N (P 2) - (N:ℝ)^3 * squares w)) / (C * denominator K N w) :=
    (mul_div_mul_left _ _ hc.ne').symm
  have ha : numerator K N w / denominator K N w =
      (C * numerator K N w) / (C * denominator K N w) :=
    (mul_div_mul_left _ _ hc.ne').symm
  dsimp only
  rw [hb,ha,result,lower,max_le_iff,max_lt_iff]
  have hv := mul_pos hc hd
  have hdv : (K:ℝ)*N^2 * denominator K N w = C * denominator K N w := rfl
  rw [hdv]
  constructor
  · constructor <;> apply (div_le_div_iff_of_pos_right hv).mpr
    · unfold C;linarith
    · unfold C;linarith
  rintro ⟨v,hv0,hinc⟩
  have hi := (compares hw v).2 hinc
  have hm : v ∈ S := mem_erase.mpr ⟨hv0,mem_univ _⟩
  have ht : ∑ u ∈ S, c u < ∑ u ∈ S, optimum K w u :=
    sum_lt_sum (fun i _ => le_trans (le_max_left _ _) (hh i))
      ⟨v,hm,lt_of_le_of_lt (le_max_left _ _) hi⟩
  have hu : ∑ u ∈ S, g u < ∑ u ∈ S, optimum K w u :=
    sum_lt_sum (fun i _ => le_trans (le_max_right _ _) (hh i))
      ⟨v,hm,lt_of_le_of_lt (le_max_right _ _) hi⟩
  constructor <;> apply (div_lt_div_iff_of_pos_right hv).mpr <;> unfold C <;> linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
