import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateProposition
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateFirst
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateSeparation

/-! All seven Table II rows with Proposition 2 on the full feedback intervals. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate

theorem tableII_1 : separation (1/100) (3/100) 1.270011 (7/100) 1.338668 1.346053 := by
  refine separation_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · convert upper0 using 1 <;> norm_num
  · convert upper1 using 1 <;> norm_num
  · convert lower0 using 1 <;> norm_num

theorem tableII_2 : separation (1/20) (1/20) 0.706458 (1/10) 0.708189 0.714496 := by
  refine separation_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · convert upper2 using 1 <;> norm_num
  · convert upper3 using 1 <;> norm_num
  · convert lower2 using 1 <;> norm_num

theorem tableII_3 : separation (1/10) (2/25) 0.426920 (3/25) 0.441719 0.445220 := by
  refine separation_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · convert upper4 using 1 <;> norm_num
  · convert upper5 using 1 <;> norm_num
  · convert lower4 using 1 <;> norm_num

theorem tableII_4 : separation (1/5) (3/25) 0.191898 (4/25) 0.190369 0.196685 := by
  refine separation_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · convert upper6 using 1 <;> norm_num
  · convert upper7 using 1 <;> norm_num
  · convert lower6 using 1 <;> norm_num

theorem tableII_5 : separation (3/10) (4/25) 0.076520 (19/100) 0.074562 0.077238 := by
  refine separation_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · convert upper8 using 1 <;> norm_num
  · convert upper9 using 1 <;> norm_num
  · convert lower8 using 1 <;> norm_num

theorem tableII_6 : separation (2/5) (21/100) 0.016290 (11/50) 0.017408 0.018129 := by
  refine separation_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · convert upper10 using 1 <;> norm_num
  · convert upper11 using 1 <;> norm_num
  · convert lower10 using 1 <;> norm_num

theorem tableII_7 : separation (9/20) (23/100) 0.003980 (6/25) 0.003928 0.004465 := by
  refine separation_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · convert upper12 using 1 <;> norm_num
  · convert upper13 using 1 <;> norm_num
  · convert lower12 using 1 <;> norm_num

open Lean Elab Command in
run_cmd do
  for result in #[``tableII_1,``tableII_2,``tableII_3,``tableII_4,``tableII_5,``tableII_6,``tableII_7] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
