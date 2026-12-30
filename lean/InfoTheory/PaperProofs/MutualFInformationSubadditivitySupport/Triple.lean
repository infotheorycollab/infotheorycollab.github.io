import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Expansion
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Squeeze
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Rare

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def trio : Law (Fin 3) where
  w _ := 1/3
  nn _ := by norm_num
  total := by norm_num [Fin.sum_univ_three]

def wave : Fin 3 → ℝ := ![1,0,-1]
def peak (a : ℝ) : Fin 3 → ℝ := ![1+a,1-a,1]

theorem wave_mean : trio.E wave = 0 := by
  norm_num [Law.E,trio,wave,Fin.sum_univ_three]

theorem peak_col (a : ℝ) (hl : -1 < a) (hu : a < 1) : Column trio (peak a) := by
  constructor
  · intro x
    fin_cases x <;> simp [peak] <;> linarith
  · simp [Law.E,trio,peak,Fin.sum_univ_three]
    ring

theorem peak_correct (f : ℝ → ℝ) (a u : ℝ) :
    correction f trio (peak a) wave u = a*(deriv f (1+u)-deriv f 1)/3 := by
  simp [correction,Law.E,trio,peak,wave,Fin.sum_univ_three,path]
  ring

theorem peak_zero (h1 : f 1 = 0) {a : ℝ} (ha : Column trio (peak a)) :
    K f trio (peak a) (path wave 0) = 0 := by
  rw [path_zero,K_one h1 ha.2]

theorem Binary.second (h : Binary f) (hg : Generator f) (hf : Smooth f) :
    DifferentiableAt ℝ (deriv f) 1 := by
  have hp := peak_col (1/2) (by norm_num) (by norm_num)
  have hn := peak_col (-(1/2)) (by norm_num) (by norm_num)
  have hx : Fintype.card (Fin 3) ≤ 4 := by norm_num
  obtain ⟨m,hm⟩ := Valid.sep (h.step1 hx hf hg.2 hp) wave_mean
  obtain ⟨n,hn'⟩ := Valid.sep (h.step1 hx hf hg.2 hn) wave_mean

  apply derivative_squeeze (peak_zero hg.2 hp) (peak_zero hg.2 hn) hm hn'
    (a := T f trio (peak (1/2)) (path wave 1))
    (b := T f trio (peak (-(1/2))) (path wave 1))
  · convert K_expansion hf (hf.cont hg one_pos) hg.2 hp wave_mean using 1
    ext u
    rw [peak_correct]
    ring
  · convert K_expansion hf (hf.cont hg one_pos) hg.2 hn wave_mean using 1
    ext u
    rw [peak_correct]
    ring

open Lean in
run_cmd do
  for n in #[``trio, ``wave, ``peak, ``wave_mean, ``peak_col, ``peak_correct, ``peak_zero, ``Binary.second] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
