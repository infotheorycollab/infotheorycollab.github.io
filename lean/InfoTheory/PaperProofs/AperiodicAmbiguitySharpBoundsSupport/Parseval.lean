module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Peaks

/-! Weighted Parseval bound and equality classification for uniform weights. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset
variable {K N Z L : ℕ}

def denominator (K N : ℕ) (w : Fin L → ℝ) :=
  K * weighted w N (fun m => m) - N * squares w

def numerator (K N : ℕ) (w : Fin L → ℝ) :=
  K * weighted w N (fun m => m^2) - (N : ℝ)^2 * squares w

theorem parseval_weighted [NeZero K] [NeZero N] (hl : L ≤ Z ∨ Z = N)
    {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a) (hd : 0 < denominator K N w) :
    numerator K N w / denominator K N w ≤ theta K N Z ^ 2 := by
  apply minimax_pow
  intro F
  let A := fun (_i _j : Fin K) (a b : Fin L) => (overlap N a b : ℝ)^2
  have h (i j : Fin K) (a b : Fin L) :
      A i j a b ≤ peak F Z ^ 2 * (overlap N a b : ℝ) +
        if i = j ∧ a = b then (N : ℝ)^2 - peak F Z^2*N else 0 := by
    unfold A
    split_ifs with hh
    · rcases hh with ⟨rfl,rfl⟩
      simp [overlap]
    rw [add_zero,sq (overlap N a b : ℝ)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    let t := (a.val : ℤ)-b.val
    by_cases ht : t.natAbs < Z
    · exact floor_sq (F.unit i) (F.unit j) t (fun v => off_le F i j t v ht
        (fun ⟨h1,h2,_⟩ => hh ⟨h1,Fin.ext (by unfold t at h2;omega)⟩))
    have hz : overlap N a b = 0 := by unfold overlap; unfold t at ht; omega
    rw [hz,Nat.cast_zero]
    exact sq_nonneg _
  have hh := sum_with_diagonal A hw N (peak F Z^2) ((N : ℝ)^2-peak F Z^2*N) h
  have he (a b : Fin L) : (∑ i, ∑ j, A i j a b) = (K : ℝ)^2*(overlap N a b : ℝ)^2 := by
    simp [A];ring
  simp_rw [he] at hh
  have he' : (∑ a, ∑ b, w a * w b * ((K : ℝ)^2 * (overlap N a b : ℝ)^2)) =
      (K : ℝ)^2 * weighted w N (fun m => m^2) := by
    simp only [weighted,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he'] at hh
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (show 0 < (K : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K))
  unfold numerator denominator
  linarith

def ones (L : ℕ) := fun _ : Fin L => (1 : ℝ)

theorem uniform_gap (K N L : ℕ) (x : ℝ) :
    x * denominator K N (ones L) - numerator K N (ones L) =
      ∑ a : Fin L, ∑ b : Fin L,
        ((K : ℝ) - if a = b then 1 else 0) * overlap N a b * (x - overlap N a b) := by
  have he (a b : Fin L) :
      ((K : ℝ) - if a = b then 1 else 0) * overlap N a b * (x - overlap N a b) =
      x*(K*(overlap N a b : ℝ)) - K*(overlap N a b : ℝ)^2 -
        if a = b then x*N - (N : ℝ)^2 else 0 := by
    by_cases h : a = b
    · subst b; simp [overlap]; ring
    simp only [h,ite_false]
    ring
  simp only [he, sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    denominator,numerator,weighted,squares,ones,one_mul,one_pow,mul_sum,mul_sub]
  ring_nf

theorem uniform_denominator (K N L : ℕ) :
    denominator K N (ones L) =
      ∑ a : Fin L, ∑ b : Fin L, ((K : ℝ) - if a = b then 1 else 0) * overlap N a b := by
  have he (a b : Fin L) : ((K : ℝ) - if a = b then 1 else 0) * overlap N a b =
      K*(overlap N a b : ℝ) - if a = b then (N : ℝ) else 0 := by
    by_cases h : a = b
    · subst b; simp [overlap]; ring
    simp [h]
  simp [denominator,weighted,squares,ones,he,sum_sub_distrib,mul_sum,mul_comm]

theorem uniform_positive (hk : 1 ≤ K) (hn : 2 ≤ N) (hl : 1 ≤ L) (h : 2 ≤ K ∨ 2 ≤ L) :
    0 < denominator K N (ones L) := by
  rw [uniform_denominator]
  have hk' : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp (a b : Fin L) :
      0 ≤ ((K : ℝ) - if a = b then 1 else 0) * overlap N a b :=
    mul_nonneg (by split <;> linarith) (Nat.cast_nonneg _)
  let a : Fin L := ⟨0,by omega⟩
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => hp i j) ⟨a,mem_univ _,?_⟩
  refine sum_pos' (fun j _ => hp a j) ?_
  rcases h with h|h
  · have hK : 1 < (K : ℝ) := by exact_mod_cast show 1 < K by omega
    refine ⟨a,mem_univ _,?_⟩
    simp [overlap]
    exact mul_pos (sub_pos.mpr hK) hn'
  let b : Fin L := ⟨1,by omega⟩
  have hne : a ≠ b := by simp [a,b]
  have he : 0 < overlap N a b := by unfold overlap; simp [a,b];omega
  exact ⟨b,mem_univ _,by rw [ite_eq_right hne,sub_zero]; exact mul_pos (by linarith) (by exact_mod_cast he)⟩

theorem single_uniform (hn : 2 ≤ N) (hl : 2 ≤ L) :
    let R := numerator 1 N (ones L) / denominator 1 N (ones L)
    (L = 2 ∨ N = 2 → R = N-1) ∧ (3 ≤ L → 3 ≤ N → R < N-1) := by
  let f := fun a b : Fin L =>
    ((1 : ℝ) - if a = b then 1 else 0) * overlap N a b * ((N : ℝ)-1-overlap N a b)
  have hd := uniform_positive (K := 1) le_rfl hn (by omega : 1 ≤ L) (Or.inr hl)
  have he : ((N : ℝ)-1)*denominator 1 N (ones L) - numerator 1 N (ones L) =
      ∑ a, ∑ b, f a b := by simpa only [Nat.cast_one] using uniform_gap 1 N L (N-1)
  have hf (a b : Fin L) (h : a ≠ b) : (overlap N a b : ℝ) ≤ N-1 := by
    have h' : a.val ≠ b.val := fun h' => h (Fin.ext h')
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ N)]
    exact_mod_cast (show overlap N a b ≤ N-1 by unfold overlap;omega)
  constructor
  · intro h
    have hz (a b : Fin L) : f a b = 0 := by
      by_cases hh : a = b
      · simp [f,hh]
      have h' : a.val ≠ b.val := fun h' => hh (Fin.ext h')
      have hv : overlap N a b = 0 ∨ overlap N a b = N-1 := by
        unfold overlap; omega
      rcases hv with hv|hv
      · simp [f,hv]
      simp [f,hv,Nat.cast_sub (by omega : 1 ≤ N)]
    simp only [hz,sum_const_zero] at he
    rw [div_eq_iff hd.ne']
    linarith
  intro hL hN
  have hnn (a b : Fin L) : 0 ≤ f a b := by
    by_cases hij : a = b
    · simp [f,hij]
    simp only [f,ite_eq_right hij,sub_zero,one_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hf a b hij))
  have hpos : 0 < ∑ a, ∑ b, f a b := by
    let a : Fin L := ⟨0,by omega⟩
    let b : Fin L := ⟨2,by omega⟩
    have hne : a ≠ b := by simp [a,b]
    have hm : overlap N a b = N-2 := by simp [a,b,overlap]
    have hn' : 2 < (N : ℝ) := by exact_mod_cast show 2 < N by omega
    refine sum_pos' (fun i _ => sum_nonneg fun j _ => hnn i j)
      ⟨a,mem_univ _,sum_pos' (fun j _ => hnn a j) ⟨b,mem_univ _,?_⟩⟩
    simp only [f,hm,Nat.cast_sub hn,ite_eq_right hne,Nat.cast_ofNat,sub_zero,one_mul]
    exact mul_pos (by linarith) (by linarith)
  rw [div_lt_iff₀ hd]
  linarith

theorem multiple_uniform (hk : 2 ≤ K) (hn : 2 ≤ N) (hl : 1 ≤ L) :
    let R := numerator K N (ones L) / denominator K N (ones L)
    (L = 1 → R = N) ∧ (2 ≤ L → R < N) := by
  have hd := uniform_positive (by omega : 1 ≤ K) hn hl (Or.inl hk)
  have he := uniform_gap K N L N
  let f := fun a b : Fin L =>
    ((K : ℝ) - if a = b then 1 else 0) * overlap N a b * ((N : ℝ)-overlap N a b)
  constructor
  · intro h
    subst L
    simp [denominator,numerator,squares,weighted,ones,overlap] at hd ⊢
    rw [div_eq_iff (by linarith)]
    ring
  intro hL
  have hk' : 1 < (K : ℝ) := by exact_mod_cast show 1 < K by omega
  have hnn (a b : Fin L) : 0 ≤ f a b := by
    have hm : (overlap N a b : ℝ) ≤ N := by exact_mod_cast (Nat.sub_le N _)
    exact mul_nonneg (mul_nonneg (by split <;> linarith) (Nat.cast_nonneg _)) (sub_nonneg.mpr hm)
  have hpos : 0 < ∑ a, ∑ b, f a b := by
    let a : Fin L := ⟨0,by omega⟩
    let b : Fin L := ⟨1,by omega⟩
    have hne : a ≠ b := by simp [a,b]
    have hm : overlap N a b = N-1 := by simp [a,b,overlap]
    have hn' : 1 < (N : ℝ) := by exact_mod_cast show 1 < N by omega
    refine sum_pos' (fun i _ => sum_nonneg fun j _ => hnn i j)
      ⟨a,mem_univ _,sum_pos' (fun j _ => hnn a j) ⟨b,mem_univ _,?_⟩⟩
    simp only [f,hm,Nat.cast_sub (by omega : 1 ≤ N),ite_eq_right hne,Nat.cast_one,sub_zero]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [div_lt_iff₀ hd]
  unfold f at hpos
  linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
