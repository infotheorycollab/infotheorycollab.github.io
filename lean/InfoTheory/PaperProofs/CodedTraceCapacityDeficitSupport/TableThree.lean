import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q1
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q2
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q3
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q4
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q5
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q6
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q7
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q8
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid2Q9
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid3Q1
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid3Q2
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid3Q3
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid3Q4
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid3Q6
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid3Q7
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid3Q8
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Grid3Q9
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Inputs3

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

/-- The center point in the three-trace column is already a Table II witness. -/
private theorem center : GridBound 5 3 (by decide : 5 ≤ 10) (575443/1000000) := by
  simp only [GridBound,gridChannel,Nat.cast_ofNat,show (5:ℝ)/10=1/2 by norm_num]
  exact ⟨certified_half_3.1,certified_half_3.2.1⟩

/-- One Table III row, in millionths. The deletion probability is k/10. -/
def GridLine (k b₂ c₂ b₃ c₃ : ℕ) : Prop :=
  ∃ hk : k ≤ 10,
  1 - ((k:ℝ)/10)^2 = (b₂:ℝ)/1000000 ∧
  GridBound 6 2 hk ((c₂:ℝ)/1000000) ∧
  1 - ((k:ℝ)/10)^3 = (b₃:ℝ)/1000000 ∧
  GridBound 5 3 hk ((c₃:ℝ)/1000000)

/-- The four columns after the deletion probability, in millionths. -/
def printedGrid : Fin 9 → ℕ × ℕ × ℕ × ℕ :=
  ![(990000, 943061, 999000, 988279),
    (960000, 819066, 992000, 930010),
    (910000, 678917, 973000, 826806),
    (840000, 548802, 936000, 701567),
    (750000, 437403, 875000, 575443),
    (640000, 344410, 784000, 459547),
    (510000, 266543, 657000, 356559),
    (360000, 198036, 488000, 264635),
    (190000, 126126, 271000, 171758)]

theorem table_three (i : Fin 9) :
    GridLine (i.val + 1) (printedGrid i).1 (printedGrid i).2.1
      (printedGrid i).2.2.1 (printedGrid i).2.2.2 := by
  fin_cases i
  · change GridLine 1 990000 943061 999000 988279
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q1.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using Grid3Q1.bound⟩
  · change GridLine 2 960000 819066 992000 930010
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q2.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using Grid3Q2.bound⟩
  · change GridLine 3 910000 678917 973000 826806
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q3.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using Grid3Q3.bound⟩
  · change GridLine 4 840000 548802 936000 701567
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q4.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using Grid3Q4.bound⟩
  · change GridLine 5 750000 437403 875000 575443
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q5.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using center⟩
  · change GridLine 6 640000 344410 784000 459547
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q6.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using Grid3Q6.bound⟩
  · change GridLine 7 510000 266543 657000 356559
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q7.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using Grid3Q7.bound⟩
  · change GridLine 8 360000 198036 488000 264635
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q8.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using Grid3Q8.bound⟩
  · change GridLine 9 190000 126126 271000 171758
    exact ⟨by decide, by norm_num, by simpa only [Nat.cast_ofNat] using Grid2Q9.bound,
      by norm_num, by simpa only [Nat.cast_ofNat] using Grid3Q9.bound⟩

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  let axs ← collectAxioms ``table_three
  let extra := axs.filter fun ax => !#[``propext,``Classical.choice,``Quot.sound].contains ax
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
