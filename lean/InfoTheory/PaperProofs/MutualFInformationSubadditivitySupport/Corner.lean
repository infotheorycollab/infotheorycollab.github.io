import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.ChannelGap

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


namespace Corner

def prior : Law (Fin 4) where
  w := ![1/50,1/50,3/50,45/50]
  nn := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_four]

def output := two (one_pos : (0:ℝ)<1) (show (0:ℝ)<3 by norm_num)

def lo : Fin 4 → ℝ := ![7/2,1,1/6,1]
def hi : Fin 4 → ℝ := ![1/6,1,23/18,1]
def table := pair lo hi
def pulse : Fin 4 → ℝ := ![1,-1,0,0]

theorem lo_col : Column prior lo := by
  constructor
  · intro i
    fin_cases i <;> norm_num [lo]
  · norm_num [Law.E,prior,lo,Fin.sum_univ_four]

theorem hi_col : Column prior hi := by
  constructor
  · intro i
    fin_cases i <;> norm_num [hi]
  · norm_num [Law.E,prior,hi,Fin.sum_univ_four]

theorem cols : Columns prior output table := by
  apply two_cols _ _ lo_col hi_col
  intro i
  fin_cases i <;> norm_num [lo,hi]

theorem channel_entries : cols.channel.W true = ![7/8,1/4,1/24,1/4] := by
  ext i
  fin_cases i <;> norm_num [Columns.channel,output,two,table,pair,lo]

theorem channel_strict : cols.channel.Strict := cols.strict (two_pos _ _)

theorem mean : prior.E pulse = 0 := by norm_num [Law.E,prior,pulse,Fin.sum_univ_four]
theorem abs_mean : prior.E (fun i => |pulse i|) = 1/25 := by
  norm_num [Law.E,prior,pulse,Fin.sum_univ_four]
theorem cross_lo : cross prior lo pulse = 1/20 := by
  norm_num [cross,Law.E,prior,pulse,lo,Fin.sum_univ_four]
theorem cross_hi : cross prior hi pulse = -(1/60) := by
  norm_num [cross,Law.E,prior,pulse,hi,Fin.sum_univ_four]

theorem good {t : ℝ} (ht : 0 < t) (ht' : t < 1) : Good pulse t := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [path,pulse] <;> linarith

theorem gap_exact (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    G f prior output table pulse t =
      I f prior (cols.channel.prod (osc_cols mean (good ht ht')).channel) -
      I f prior cols.channel - I f prior (osc_cols mean (good ht ht')).channel :=
  G_exact cols.rep cols f mean (good ht ht')

end Corner

open Lean in
run_cmd do
  for n in #[``Corner.prior, ``Corner.output, ``Corner.lo, ``Corner.hi, ``Corner.table, ``Corner.pulse, ``Corner.lo_col, ``Corner.hi_col, ``Corner.cols, ``Corner.channel_entries, ``Corner.channel_strict, ``Corner.mean, ``Corner.abs_mean, ``Corner.cross_lo, ``Corner.cross_hi, ``Corner.good, ``Corner.gap_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
