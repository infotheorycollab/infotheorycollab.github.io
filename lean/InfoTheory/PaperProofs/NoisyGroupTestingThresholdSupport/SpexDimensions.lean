import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainProfile

/-! Integer dimensions, the floor error budget, and bounds on the load. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Filter Topology
noncomputable section

def repetitions (b : ℝ) (s n : ℕ) := ⌈b*Real.log n / s⌉₊
def buckets (x : ℝ) (J k : ℕ) := ⌈(k:ℝ)/(x*J)⌉₊+1

theorem bucket_budget {x z ρ : ℝ} {J k s : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hρ : 0 < ρ) (hJ : 0 < J) (hk : 0 < k) (hs : 0 < s) :
    let B := buckets x J k
    let m := ⌊((x+z)/s)*(B-1:ℝ)⌋₊
    let b := ⌊(B:ℝ)*ρ⌋₊
    1 < B ∧ (m:ℝ)/(B-1:ℝ) ≤ (x+z)/s ∧
      (k:ℝ)*((x+z)/x)/(J*s:ℕ) ≤ m+1 ∧ (b:ℝ) ≤ B*ρ ∧
      (k:ℝ) ≤ (x*J/ρ)*(b+1:ℝ) := by
  intro B m b
  have hk' : (0:ℝ) < k := by positivity
  have hB : (k:ℝ)/(x*J) ≤ (B-1:ℝ) := by
    unfold B buckets
    push_cast
    simpa using Nat.le_ceil ((k:ℝ)/(x*J))
  have hB₀ := (div_pos hk' (show 0 < x*J by positivity)).trans_le hB
  have hB₁ : (1:ℝ) < B := by linarith
  refine ⟨by exact_mod_cast hB₁, (div_le_iff₀ hB₀).mpr (Nat.floor_le (by positivity)),
    ?_,Nat.floor_le (by positivity),?_⟩
  · refine le_trans ?_ (Nat.lt_floor_add_one _).le
    rw [show (k:ℝ)*((x+z)/x)/(J*s:ℕ) = ((x+z)/s)*(k/(x*J)) by push_cast; field_simp]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  · have hf : (B:ℝ)*ρ ≤ b+1 := (Nat.lt_floor_add_one _).le
    have ht := (div_le_iff₀ (show 0 < x*J by positivity)).mp hB
    calc
      _ ≤ x*J/ρ*((B:ℝ)*ρ) := by
        rw [show x*J/ρ*((B:ℝ)*ρ) = B*(x*J) by field_simp]
        exact ht.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)

theorem repetitions_lower {s : ℕ} (hs : 0 < s) (b : ℝ) (n : ℕ) :
    b*Real.log n ≤ ((repetitions b s n * s:ℕ):ℝ) := by
  rw [Nat.cast_mul]
  exact (div_le_iff₀ (show (0:ℝ) < s by positivity)).mp (Nat.le_ceil _)

theorem repetitions_eventual {s : ℕ} (hs : 0 < s) {b η : ℝ} (hb : 0 < b) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, let D := repetitions b s n * s;
      (b/2)*Real.log (n+1:ℝ) ≤ D ∧ 4 ≤ η*D := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),hl.eventually_ge_atTop (4/(η*b))] with n hn h
  have h' := (div_le_iff₀ (mul_pos he hb)).mp h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm : Real.log (n+1:ℝ) ≤ 2*Real.log n := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,← Real.log_pow]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hd := repetitions_lower hs b n
  refine ⟨?_,?_⟩
  · linarith only [hd,mul_le_mul_of_nonneg_left hm hb.le]
  · simp only [Function.comp_apply] at h'
    linarith only [h',mul_le_mul_of_nonneg_left hd he.le]

end
end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``bucket_budget,``repetitions_eventual] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
