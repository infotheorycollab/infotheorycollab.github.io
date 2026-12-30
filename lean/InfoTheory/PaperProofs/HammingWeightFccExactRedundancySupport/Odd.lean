import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Limits

/-! # Limiting odd cuts and the odd-clique envelope, Theorem 5 -/

noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open Filter Finset
open scoped Topology

variable {α : ℝ} {k j : ℕ}

def line (k : ℕ) (α : ℝ) := 4-2/(k+1:ℝ)-(4*k-1:ℝ)/3*α
def knot (k : ℕ) : ℝ := 3/(2*(k+1:ℝ)*(k+2))
def lines (α : ℝ) := {y | ∃ k : ℕ, 1 ≤ k ∧ y = line k α}

theorem affine_limit (ha : 0 < α) (A B D C : ℕ)
    (h : ∀ T t, 0 < T → A*t ≤ B*T+D*Limit T t+C) :
    (A:ℝ) ≤ B*α+D*curve .full α := by
  have hh : Tendsto (fun t : ℕ => (B:ℝ)*α+D*scaledRate .full α t+C/(t:ℝ)) atTop
      (𝓝 ((B:ℝ)*α+D*curve .full α)) := by
    simpa using ((tendsto_const_nhds (x := (B:ℝ)*α)).add
      ((tendsto_const_nhds (x := (D:ℝ))).mul (curve_limit .full ha))).add
      (tendsto_const_div_atTop_nhds_zero_nat (C:ℝ))
  apply ge_of_tendsto hh
  filter_upwards [width_pos ha,eventually_ge_atTop 1] with t hT ht
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hg : (A:ℝ)*t ≤ B*(⌊α*t⌋₊:ℝ)+D*(Limit ⌊α*t⌋₊ t:ℝ)+C := by
    exact_mod_cast h _ t hT
  have hx := mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ α*t by positivity))
    (Nat.cast_nonneg B)
  unfold scaledRate
  rw [rate]
  field_simp
  linarith

theorem weighted_raw (ha : 0 < α) (m k : ℕ) (w : ℕ → ℕ) {M : ℕ}
    (hs : ∑ i ∈ range m, w i = 2*M+1) :
    2*(pairs m w (fun _ _ => 1):ℝ) ≤
      (pairs m w (spanCoeff k):ℝ)*α + M*(M+1:ℝ)*curve .full α := by
  have h := affine_limit ha (2*pairs m w (fun _ _ => 1)) (pairs m w (spanCoeff k))
    (M*(M+1)) (2*(M*(M+1))) (by
      intro T t hT
      have he := odd_cut hT t m k w hs
      rw [split_cost hT] at he
      have hh := cut_bound w hs (fun a => decide (a < k))
      nlinarith only [he,hh,Nat.zero_le (pairs m w (fun _ _ => 1))])
  push_cast at h
  exact h

theorem weighted_limit (ha : 0 < α) (m k : ℕ) (w : ℕ → ℕ) {M : ℕ}
    (hm : 0 < M) (hs : ∑ i ∈ range m, w i = 2*M+1) :
    ((2*M+1:ℝ)^2-(∑ i ∈ range m, w i ^ 2:ℕ))/(M*(M+1):ℝ) -
      (pairs m w (spanCoeff k):ℝ)/(M*(M+1):ℝ)*α ≤ curve .full α := by
  have he := pair_weight m w
  rw [hs] at he
  have he' : 2*(pairs m w (fun _ _ => 1):ℝ)+(∑ i ∈ range m,w i ^ 2:ℕ) = (2*M+1:ℝ)^2 := by
    exact_mod_cast he
  rw [div_mul_eq_mul_div, ← sub_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [weighted_raw ha m k w hs]

theorem line_lower (ha : 0 < α) (hk : 0 < k) : line k α ≤ curve .full α := by
  have hx := affine_limit ha (6*(2*k+1)) ((k+1)*(4*k-1)) (3*(k+1)) 0
    (fun T t hT => by have h := mantel hT t hk; omega)
  rw [Nat.cast_mul (k+1),Nat.cast_sub (show 1 ≤ 4*k by omega)] at hx
  push_cast at hx
  unfold line
  field_simp
  linarith

theorem fifteen_lower (ha : 0 < α) : 48/13-818/117*α ≤ curve .full α := by
  have h := affine_limit ha 432 818 117 0 (fun T t hT => by have := fifteen_bound hT t; omega)
  norm_num at h
  linarith

theorem line_diff (j k : ℕ) (α : ℝ) :
    line j α - line k α = ((j:ℝ)-k)*(2/((k+1:ℝ)*(j+1))-4*α/3) := by
  unfold line
  field_simp
  ring

theorem adjacent (k : ℕ) (α : ℝ) :
    line (k+1) α = line k α ↔ α = knot k := by
  rw [← sub_eq_zero,line_diff]
  unfold knot
  push_cast
  rw [add_sub_cancel_left,one_mul,sub_eq_zero]
  field_simp
  constructor <;> intro h <;> linarith

theorem right_lines (hk : k < j) (ha : knot k ≤ α) : line j α ≤ line k α := by
  rw [← sub_nonpos,line_diff]
  apply mul_nonpos_of_nonneg_of_nonpos (by exact sub_nonneg.mpr (by exact_mod_cast hk.le))
  have he : (k:ℝ)+2 ≤ j+1 := by
    have : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
    linarith
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : (0:ℝ) < (k+1:ℝ)*(k+2)) (mul_le_mul_of_nonneg_left he (by positivity))
  rw [sub_nonpos]
  refine hh.trans ?_
  unfold knot at ha
  field_simp at ha ⊢
  linarith

theorem left_lines (hk : j < k) (ha : α ≤ knot (k-1)) : line j α ≤ line k α := by
  rw [← sub_nonpos,line_diff]
  apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hk.le))
  rw [sub_nonneg]
  have h0 : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have he : (j:ℝ)+1 ≤ k := by exact_mod_cast hk
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : (0:ℝ) < (k+1:ℝ)*(j+1)) (mul_le_mul_of_nonneg_left he (by positivity))
  refine le_trans ?_ hh
  unfold knot at ha
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,sub_add_cancel,show (k:ℝ)-1+2=k+1 by ring] at ha
  field_simp at ha ⊢
  linarith

theorem line_max (hk : 0 < k) (ha : knot k ≤ α) (hb : α ≤ knot (k-1)) :
    sSup (lines α) = line k α := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨k,hk,rfl⟩,?_⟩
  rintro _ ⟨j,_,rfl⟩
  rcases lt_trichotomy j k with h|rfl|h
  · exact left_lines h hb
  · exact le_rfl
  · exact right_lines h ha

theorem fifteen_strict (ha : 18/553 < α) (hb : α < 3/77) :
    sSup (lines α) < 48/13-818/117*α := by
  by_cases h : knot 5 ≤ α
  · rw [line_max (k := 5) (by decide) h (by norm_num [knot]; linarith)]
    norm_num [line]
    linarith
  · rw [line_max (k := 6) (by decide) (by norm_num [knot]; linarith) (le_of_not_ge h)]
    norm_num [line]
    linarith

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
