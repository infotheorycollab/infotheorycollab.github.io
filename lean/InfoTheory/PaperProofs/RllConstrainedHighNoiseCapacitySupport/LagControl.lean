import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StabilityBudget

/-! A pointwise error at one lag forces a positive contribution over
a full interval of nearby lags. All estimates are finite. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

variable {S : StationaryInput}

lemma lag_error_step (hL : S.Legal) (k : ℕ) :
    |lagError S (k+1)-lagError S k| ≤ 4*S.bias := by
  have he : |ramp S.bias (k+1)-ramp S.bias k| ≤ 2*S.bias := by
    unfold ramp
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [Nat.cast_succ,show 1-2*S.bias*(k+1:ℝ)-(1-2*S.bias*k) = -(2*S.bias) by ring,
      abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) (stationary_lags S hL).1)]
  have h := (stationary_steps S hL k).2
  unfold lagError
  rw [abs_le] at he h ⊢
  constructor <;> linarith

lemma lag_error_interval (hL : S.Legal) {k j : ℕ} (h : k ≤ j) :
    |lagError S k| ≤ |lagError S j| + 4*S.bias*((j:ℝ)-k) := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have he := (abs_sub_abs_le_abs_sub (lagError S j) (lagError S (j+1))).trans
      ((abs_sub_comm _ _).trans_le (lag_error_step hL j))
    rw [Nat.cast_succ]
    linarith only [he,ih]

lemma stabilityCost_bias (S : StationaryInput) (J s x B : ℝ) (hx : 0 ≤ x) :
    (s*S.bias-biasOpt J)^2/8 ≤ stabilityCost S J s x B := by
  unfold stabilityCost lagSquares
  exact le_add_of_nonneg_right (by positivity)

lemma stabilityCost_lags (S : StationaryInput) (J s x B : ℝ) :
    x*lagSquares S ⌊B*s⌋₊/2 ≤ stabilityCost S J s x B := by
  unfold stabilityCost
  exact le_add_of_nonneg_left (by positivity)

theorem uniform_lag_control (hL : S.Legal) {s x B J δ : ℝ}
    (hx : 0 < x) (hs : s*x = 1) (ha : s*S.bias ≤ 2)
    (hδ : 0 < δ) (hu : δ ≤ 1)
    (he : stabilityCost S J s x (B+1) < δ^3/128)
    (k : ℕ) (hk : (k:ℝ) ≤ B*s) :
    |lagError S k| < δ := by
  have hsp : 0 < s := pos_of_mul_pos_left (by linarith only [hs] : 0 < s*x) hx.le
  obtain ⟨hd,hl,hr⟩ := stationary_lags S hL
  by_cases hz : k = 0
  · have h0 : S.r 0 = 1 := by exact (hr 0).antisymm (by simpa using hl 0)
    simpa [hz,lagError,ramp,h0] using hδ
  by_contra! hbad
  let N := ⌈δ*s/16⌉₊
  let I := Ico (k-1) (k-1+N)
  have near (j : ℕ) (hj : j ∈ I) :
      k ≤ j+1 ∧ ((j+1:ℕ):ℝ) - k ≤ δ*s/16 := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    have hn : (N:ℝ) < δ*s/16+1 := Nat.ceil_lt_add_one (by positivity)
    have hj' : ((j+1:ℕ):ℝ) + 1 ≤ k+(N:ℝ) :=
      by exact_mod_cast (show j+1+1 ≤ k+N by omega)
    exact ⟨by omega, by linarith only [hj',hn]⟩
  have hI : I ⊆ range ⌊(B+1)*s⌋₊ := by
    intro j hj
    rw [mem_range,← Nat.succ_le_iff]
    apply Nat.le_floor
    linarith only [hk,(near j hj).2,mul_le_mul_of_nonneg_right hu hsp.le,hsp]
  have large (j : ℕ) (hj : j ∈ I) : (δ/2)^2 ≤ lagError S (j+1)^2 := by
    obtain ⟨h1,h2⟩ := near j hj
    have h3 := lag_error_interval hL h1
    have h4 : δ/2 ≤ |lagError S (j+1)| := by
      linarith only [h3,hbad,mul_le_mul_of_nonneg_left h2 hd,
        mul_le_mul_of_nonneg_left ha hδ.le]
    simpa using pow_le_pow_left₀ (by positivity) h4 2
  have hlow : (N:ℝ)*(δ/2)^2 ≤ lagSquares S ⌊(B+1)*s⌋₊ := by
    calc
      _ = ∑ _j ∈ I, (δ/2)^2 := by simp [I,Nat.card_Ico]
      _ ≤ ∑ j ∈ I, lagError S (j+1)^2 := sum_le_sum large
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => sq_nonneg _
  have hN : δ*s/16 ≤ (N:ℝ) := Nat.le_ceil _
  have he' := (stabilityCost_lags S J s x (B+1)).trans_lt he
  linarith only [he',mul_le_mul_of_nonneg_left hlow hx.le,
    mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ δ^2*x),
    congrArg (fun z => z*δ^3) hs]

end
run_cmd do
  for result in #[``lag_error_step, ``lag_error_interval, ``stabilityCost_bias, ``stabilityCost_lags,
      ``uniform_lag_control] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
