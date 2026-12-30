import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateSandwich
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateCouplings

/-! Table III. The first three rows also include the closed-form column. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate

theorem tableIII_1 : sandwich 0.450 0.100 0.256204 0.256219 ∧ closedColumn 0.450 0.100 0.256229 := by
  refine ⟨?_,closed_of_rounding (by norm_num) (by norm_num) (by norm_num [weakExcess])⟩
  refine sandwich_of_log (u:=2/25) (s:=160342649/1000000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) ?_
  convert upper14 using 1 <;> norm_num

theorem tableIII_2 : sandwich 0.400 0.200 0.258490 0.258711 ∧ closedColumn 0.400 0.200 0.258886 := by
  refine ⟨?_,closed_of_rounding (by norm_num) (by norm_num) (by norm_num [weakExcess])⟩
  refine sandwich_of_log (u:=4/25) (s:=322773391/1000000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) ?_
  convert upper15 using 1 <;> norm_num

theorem tableIII_3 : sandwich 0.375 0.250 0.260120 0.260655 ∧ closedColumn 0.375 0.250 0.261111 := by
  refine ⟨?_,closed_of_rounding (by norm_num) (by norm_num) (by norm_num [weakExcess])⟩
  refine sandwich_of_log (u:=1/5) (s:=405465107/1000000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) ?_
  convert upper16 using 1 <;> norm_num

theorem tableIII_4 : sandwich 0.300 0.400 0.266461 0.269909 := by
  refine sandwich_of_log (u:=8/25) (s:=82911777/125000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) ?_
  convert upper17 using 1 <;> norm_num

theorem tableIII_5 : sandwich 0.250 0.500 0.271449 0.279844 := by
  refine sandwich_of_log (u:=2/5) (s:=847297859/1000000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) ?_
  convert upper18 using 1 <;> norm_num

theorem tableIII_6 : sandwich 0.200 0.600 0.276668 0.297122 := by
  refine sandwich_of_log (u:=12/25) (s:=522984277/500000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) ?_
  convert upper19 using 1 <;> norm_num

theorem tableIII_7 : sandwich 0.150 0.700 0.281871 0.328887 := by
  refine sandwich_of_log (u:=14/25) (s:=316416593/250000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) ?_
  convert upper20 using 1 <;> norm_num

theorem tableIII_8 : sandwich 0.100 0.800 0.286897 0.387618 := by
  refine sandwich_of_log (u:=16/25) (s:=47385859/31250000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) ?_
  convert upper21 using 1 <;> norm_num

open Lean Elab Command in
run_cmd do
  for result in #[``tableIII_1,``tableIII_2,``tableIII_3,``tableIII_4,``tableIII_5,``tableIII_6,``tableIII_7,``tableIII_8] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
