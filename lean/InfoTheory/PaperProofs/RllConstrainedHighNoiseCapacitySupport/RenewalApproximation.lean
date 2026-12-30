import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalOverlap

/-! Evaluating the final-cell overlap by summing a finite triangular array.
This avoids any uniformity assumption on the moving lag. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

variable {L k : ℕ}

lemma lastOverlap_left (hk : k ≤ L) :
    lastOverlap L k = (L:ℝ) - k + L/2 := by
  have he (u : Fin (L+1)) : (↑(L+u.val-k):ℝ) = (L:ℝ)-k + u.val := by
    rw [Nat.cast_sub (by omega),Nat.cast_add]
    ring
  unfold lastOverlap
  simp only [he]
  rw [← mean_uniform L]
  unfold av
  simp only [mul_add,sum_add_distrib,← sum_mul,ProbDist.sum_one,one_mul]

lemma triangular_truncation (j m : ℕ) :
    ∑ i ∈ range (m+1), (↑(i-j):ℝ) = (↑(m-j):ℝ)*(↑(m-j)+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    by_cases h : j ≤ m
    · rw [show m+1-j = m-j+1 by omega,Nat.cast_succ]
      ring
    simp [show m-j = 0 by omega,show m+1-j = 0 by omega]

lemma lastOverlap_right (hk : L ≤ k) :
    lastOverlap L k = ((↑(2*L-k):ℝ)*(↑(2*L-k)+1)/2)/((L:ℝ)+1) := by
  have he (u : Fin (L+1)) : L+u.val-k = u.val-(k-L) := by omega
  unfold lastOverlap av
  simp only [he,ProbDist.uniform,Fintype.card_fin,Nat.cast_succ,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => (↑(i-(k-L)):ℝ)) (L+1),
    triangular_truncation,show L-(k-L) = 2*L-k by omega]
  ring

lemma renewal_profile_mem (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2) :
    renewalProfile N x ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 1 ≤ (2:ℝ)*N+1 := by simp
  have hp := lt_of_lt_of_le zero_lt_one hn
  unfold renewalProfile
  split
  · exact ⟨add_nonneg (by linarith) (by positivity),
      by linarith [div_le_self hx hn]⟩
  exact ⟨by positivity,(div_le_self (sq_nonneg _) hn).trans (by nlinarith)⟩

lemma lastOverlap_error (hL : 0 < L) (hk : L ≤ k) (hu : k ≤ 2*L) :
    |lastOverlap L k - (2*(L:ℝ)-k)^2/(2*L)| ≤ 1 := by
  rw [lastOverlap_right hk,Nat.cast_sub hu,Nat.cast_mul,Nat.cast_ofNat]
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have ha : 0 ≤ 2*(L:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hu)
  have hb : 2*(L:ℝ)-k ≤ L := by linarith [show (L:ℝ) ≤ k by exact_mod_cast hk]
  set d := 2*(L:ℝ)-k
  have he : d*(d+1)/2/((L:ℝ)+1)-d^2/(2*L) = d*((L:ℝ)-d)/(2*L*(L+1)) := by
    field_simp
    ring
  rw [he,abs_of_nonneg (div_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (by positivity)),
    div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hb hp.le]

lemma overlap_numerator (hL : 0 < L) (hu : k ≤ 2*L) (n : ℕ) :
    |n*↑(L-k)+lastOverlap L k -
      (((n:ℝ)+1+1/2)*L)*renewalProfile (n+1) (k/L)| ≤ 1 := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  unfold renewalProfile
  by_cases hk : k ≤ L
  · have he : (k:ℝ)/L ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hk)
    rw [ite_eq_left he,lastOverlap_left hk,Nat.cast_sub hk]
    push_cast
    have hh : (n:ℝ)*(L-k : ℝ)+((L:ℝ)-k+L/2) -
        ((n+1+1/2:ℝ)*L)*(1-k/L+(k:ℝ)/L/(2*(n+1:ℝ)+1)) = 0 := by
      field_simp
      ring
    rw [hh,abs_zero]
    norm_num
  have he : ¬ (k:ℝ)/L ≤ 1 := by rw [div_le_one hp]; exact_mod_cast hk
  rw [ite_eq_right he,show L-k = 0 by omega,Nat.cast_zero,mul_zero,zero_add]
  have hb : ((n:ℝ)+1+1/2)*L*((2-(k:ℝ)/L)^2/(2*↑(n+1)+1)) =
      (2*(L:ℝ)-k)^2/(2*L) := by
    push_cast
    field_simp
  rw [hb]
  exact lastOverlap_error hL (by omega) hu

theorem overlap_profile (hL : 0 < L) (n k : ℕ) :
    |overlap n L k-renewalProfile (n+1) (min 2 ((k:ℝ)/L))| ≤ 9/(L:ℝ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  by_cases hu : k ≤ 2*L
  · have hk : (k:ℝ)/L ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast hu)
    rw [min_eq_right hk,overlap_formula hL,renewal_mean]
    have hf := renewal_profile_mem (n+1) (by positivity : 0 ≤ (k:ℝ)/L) hk
    have he := overlap_numerator hL hu n
    set f := renewalProfile (n+1) ((k:ℝ)/L)
    set c := ((n:ℝ)+1+1/2)*L
    have hc : (L:ℝ) ≤ c+8 := by unfold c; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := hp.trans_le hc
    rw [div_sub' hd.ne',abs_div,abs_of_pos hd]
    refine (div_le_div_of_nonneg_right ?_ hd.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hp hc)
    rw [abs_le] at he ⊢
    constructor <;> linarith only [he.1,he.2,hf.1,hf.2]
  have hk : 2 ≤ (k:ℝ)/L := (le_div_iff₀ hp).mpr (by exact_mod_cast (lt_of_not_ge hu).le)
  rw [min_eq_left hk,overlap_zero hL n (by omega)]
  norm_num [renewalProfile]
  positivity

end
run_cmd do
  for result in #[``lastOverlap_left, ``triangular_truncation, ``lastOverlap_right, ``renewal_profile_mem,
      ``lastOverlap_error, ``overlap_numerator, ``overlap_profile] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
