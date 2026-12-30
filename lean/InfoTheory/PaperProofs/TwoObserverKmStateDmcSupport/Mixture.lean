import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Frontier

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

/-- Same-parameter time sharing strictly dominates the joint-decoding
coset point in communication rate without increasing either link rate. -/
theorem dominate {p u : ℝ} (hp : 0 < p) (hp' : p < 1/2) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1,
      (1 - a) * mglFun p u ≤ u ∧
      a * (1 - binaryEntropy p) + (1 - a) * (1 + mglFun p u - u) ≤ 1 ∧
      1 + u - mglFun p u < a * (1 - binaryEntropy p) + (1 - a) := by
  have hm := increasing_curve hp hp' (left_mem_Icc.mpr zero_le_one)
    (Ioo_subset_Icc_self hu) hu.1
  rw [curve_zero] at hm
  have hg := decreasing_cost hp hp' (Ioo_subset_Icc_self hu)
    (right_mem_Icc.mpr zero_le_one) hu.2
  dsimp only at hg
  rw [curve_one] at hg
  set F := mglFun p u
  set h := binaryEntropy p
  have h0 : 0 < h := (entropy_interval hp hp').1
  have hF := h0.trans hm
  have hgap : 0 < F-u := by linarith
  have hd : 0 < h+(F-u) := by linarith
  let a := max ((F-u)/F) ((F-u)/(h+(F-u)))
  have h₁ : (F-u)/F ≤ a := le_max_left _ _
  have h₂ : (F-u)/(h+(F-u)) ≤ a := le_max_right _ _
  have he : a < (F-u)/h :=
    max_lt (div_lt_div_of_pos_left hgap h0 hm)
      (div_lt_div_of_pos_left hgap h0 (by linarith))
  refine ⟨a, ⟨(div_pos hgap hF).trans_le h₁, max_lt ?_ ?_⟩, ?_, ?_, ?_⟩
  · exact (div_lt_one hF).2 (by linarith [hu.1])
  · exact (div_lt_one hd).2 (by linarith)
  · linarith [(div_le_iff₀ hF).mp h₁]
  · linarith [(div_le_iff₀ hd).mp h₂]
  · linarith [(lt_div_iff₀ h0).mp he]

def gap (h : ℝ) := h * (1 - 2*h) / (1+h)

theorem gap_max {h : ℝ} (hh : 0 ≤ h) :
    gap h ≤ 5 - 2 * Real.sqrt 6 ∧
    (gap h = 5 - 2 * Real.sqrt 6 ↔ h = Real.sqrt (3/2) - 1) := by
  have e : Real.sqrt 6 = 2 * Real.sqrt (3/2) := by
    rw [show (6 : ℝ) = 2 ^ 2 * (3 / 2) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have g : (5 - 2 * Real.sqrt 6) * (1+h) - h * (1 - 2*h) =
      2 * (h - (Real.sqrt (3/2) - 1)) ^ 2 := by
    rw [e]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)]
  have hd : 0 < 1+h := by linarith
  unfold gap
  rw [div_le_iff₀ hd, div_eq_iff hd.ne']
  refine ⟨by nlinarith [sq_nonneg (h - (Real.sqrt (3/2) - 1))], ?_⟩
  constructor
  · intro he
    have hs : (h - (Real.sqrt (3/2) - 1)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro he
    rw [he, sub_self] at g
    rw [he]
    linarith

theorem optimal_noise :
    ∃ p ∈ Ioo (0:ℝ) (1/2), gap (binaryEntropy p) = 5 - 2 * Real.sqrt 6 := by
  let h := Real.sqrt (3/2) - 1
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
  have hh : h ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [h]
    constructor <;> nlinarith [Real.sqrt_nonneg ((3:ℝ)/2)]
  let p := invBinaryEntropy h
  have hp : binaryEntropy p = h := binaryEntropy_invBinaryEntropy hh.1.le hh.2.le
  have hm := invBinaryEntropy_mem_Icc hh.1.le hh.2.le
  refine ⟨p, ⟨hm.1.lt_of_ne ?_, hm.2.lt_of_ne ?_⟩, ?_⟩
  · intro he
    change 0 = p at he
    rw [← he, show binaryEntropy 0 = 0 by simp [binaryEntropy, negPLogP, log2]] at hp
    exact hh.1.ne hp
  · intro he
    change p = 1 / 2 at he
    rw [he, Known.binaryEntropy_half] at hp
    exact hh.2.ne' hp
  · rw [hp]
    exact (gap_max hh.1.le).2.mpr rfl

open Lean in
run_cmd do
  for n in #[``dominate, ``gap_max, ``optimal_noise] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
