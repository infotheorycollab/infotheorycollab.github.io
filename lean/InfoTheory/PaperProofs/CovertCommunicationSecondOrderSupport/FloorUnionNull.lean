import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorRecognized

/-! Null size of the deterministic recognition union restricted to weights at least half the inverse-rate weight. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def floor_support (y : Fin n → Bool) : Finset (Fin n) := univ.filter fun j => y j = true

def floorUnion (W : DMC Bool Z) (X : Fin M → Fin n → Bool) (x : ℝ) :=
  univ.filter fun z => ∃ i, x/2 ≤ (binaryWeight (X i):ℝ) ∧
    z ∈ floorRecognized W (floor_support (X i)) (log M)

theorem floor_union_null (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : 0 < binaryVariance W) :
    ∃ C > 0, ∀ {n M : ℕ} (X : Fin M → Fin n → Bool) {x : ℝ}, 0 < M → 0 < x →
      eventMass (iidDist (dmcRow W false) n) (floorUnion W X x) ≤ C/√x := by
  obtain ⟨C,hC,hrec⟩ := floor_recognized W hw hv
  refine ⟨2*C,by positivity,?_⟩
  intro n M X x hM hx
  let N := iidDist (dmcRow W false) n
  let A := fun i => floorRecognized W (floor_support (X i)) (log M)
  let H := fun i => x/2 ≤ (binaryWeight (X i):ℝ)
  let f := fun i z => if H i ∧ z ∈ A i then N.pmf z else 0
  have hf (i z) : 0 ≤ f i z := by unfold f; split; exact N.nonneg z; exact le_rfl
  rw [eventMass,floorUnion,sum_filter]
  have hpt (z) : (if ∃ i, H i ∧ z ∈ A i then N.pmf z else 0) ≤ ∑ i, f i z := by
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      exact (show N.pmf z = f i z by simp [f,hi]).trans_le
        (single_le_sum (fun j _ => hf j z) (mem_univ i))
    exact sum_nonneg fun i _ => hf i z
  refine (sum_le_sum (s := univ) fun z _ => hpt z).trans ?_
  rw [sum_comm]
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  calc
    _ ≤ ∑ _ : Fin M, 2*C/√x/(M:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : H i
      · have hs : x/2 ≤ ((floor_support (X i)).card:ℝ) := by
          simpa [H,floor_support,binaryWeight,Fintype.card_subtype] using hi
        have hp := (half_pos hx).trans_le hs
        have hr : √x ≤ 2*√((floor_support (X i)).card:ℝ) := by
          apply sqrt_le_iff.mpr
          rw [mul_pow,sq_sqrt hp.le]
          exact ⟨by positivity,by linarith⟩
        simp only [f,hi,true_and,← sum_filter,show univ.filter (fun z => z ∈ A i) = A i by ext; simp]
        refine (hrec _ (Nat.cast_pos.mp hp) (log M)).trans ?_
        rw [exp_neg,exp_log hm,← div_eq_mul_inv]
        refine div_le_div_of_nonneg_right ?_ hm.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left hr hC.le]
      simp [f,hi]
      <;> positivity
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hm.ne']

end
open Lean in
run_cmd do
  for decl in [``floor_support,
      ``floorUnion,
      ``floor_union_null] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
