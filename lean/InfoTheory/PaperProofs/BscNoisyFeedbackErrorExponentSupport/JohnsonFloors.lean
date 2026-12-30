import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonLimits

/-! Fixed offsets below the integer cutoff have the same limiting rates. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Set Filter Topology
variable {a u : ℝ}

def index (a : ℝ) (n : ℕ) := ⌊a*n⌋₊

theorem index_limit (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (index a n:ℝ)/n) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem index_grows (ha : 0 < a) : Tendsto (index a) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ha)

theorem index_shift (hu : 0 < u) (j : ℕ) :
    Tendsto (fun n : ℕ => ((index u n-j:ℕ):ℝ)/n) atTop (𝓝 u) := by
  have hh := (index_limit hu.le).sub
    ((tendsto_const_nhds (x:=(j:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(index_grows hu).eventually (eventually_ge_atTop j)] with n hn
  rw [Nat.cast_sub hn,sub_div]

theorem index_order (hu : u < a) (hu' : 0 ≤ u) :
    ∀ᶠ n : ℕ in atTop, index u n < index a n := by
  obtain ⟨b,h₁,h₂⟩ := exists_between hu
  filter_upwards [(index_limit hu').eventually (gt_mem_nhds h₁),
    (index_limit (hu'.trans hu.le)).eventually (lt_mem_nhds h₂),
    eventually_gt_atTop 0] with n hn hn' hp
  have ht : (index u n:ℝ)/n < (index a n:ℝ)/n := lt_trans hn hn'
  rw [div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))] at ht
  exact_mod_cast ht

def rising (a u : ℝ) (j n : ℕ) :=
  upRate ((index a n:ℝ)/n) (((index u n-j:ℕ):ℝ)/n) (1/n)
def falling (a u : ℝ) (j n : ℕ) :=
  downRate ((index a n:ℝ)/n) (((index u n-j:ℕ):ℝ)/n) (1/n)

theorem edge_limit (ha : 0 ≤ a) (hu : 0 < u ∧ u < 1/2) (j : ℕ) :
    Tendsto (rising a u j) atTop (𝓝 (upRate a u 0)) ∧
    Tendsto (falling a u j) atTop (𝓝 (downRate a u 0)) := by
  have h₁ := index_limit ha
  have h₂ := index_shift hu.1 j
  have h₃ := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₄ := ((tendsto_const_nhds (x:=(1:ℝ))).sub (h₂.const_mul 2))
  have h₅ := (h₁.sub h₂).mul (((tendsto_const_nhds (x:=(1:ℝ))).sub h₁).sub h₂)
  have h₆ : 0 < 1-2*u := by linarith [hu.2]
  exact ⟨(h₅.mul ((tendsto_const_nhds.sub h₂).add h₃)).div (h₄.mul (h₄.add h₃))
      (by simp [h₆.ne']),
    (h₅.mul (h₂.add h₃)).div (h₄.mul (h₄.sub h₃)) (by simp [h₆.ne'])⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``index_limit,``index_grows,``index_shift,``index_order,``edge_limit] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
