import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateWide
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateShellBounds

/-! A rational certificate for the LP1 rate at the exact tilted shell. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real Set
noncomputable section

structure Window where
  l : ℚ
  u : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  lo : ℚ
  hi : ℚ
  left : TwoLogs
  right : TwoLogs
  crit : TwoLogs
  ex : TwoLogs

def lnLo : ℚ := 6931471805599/10^13
def lnHi : ℚ := 6931471805600/10^13

theorem ln_bounds : (lnLo:ℝ) ≤ log 2 ∧ log 2 ≤ (lnHi:ℝ) := by
  have h₀ := Certificate.log_le (x:=1/2) (u:=-lnLo) (by decide +kernel)
  have h₁ := Certificate.log_le (x:=2) (u:=lnHi) (by decide +kernel)
  push_cast at h₀ h₁
  rw [one_div,log_inv] at h₀
  exact ⟨neg_le_neg_iff.mp h₀,h₁⟩

def halfQ : ℚ := 1/2
def radiusQ : ℚ := 1/2000000

theorem halfQ_cast : (halfQ:ℝ) = 1/2 := by norm_num [halfQ]
theorem radiusQ_cast : (radiusQ:ℝ) = 1/2000000 := by norm_num [radiusQ]

namespace Window

def check (w : Window) (p r : ℚ) : Bool :=
  w.left.check w.a w.a (1-w.a) &&
  w.right.check w.b w.b⁻¹ (1-w.b)⁻¹ &&
  w.crit.check w.c w.c⁻¹ (1-w.c)⁻¹ &&
  w.ex.check w.l w.l (1-w.l) &&
  decide ((0 < p ∧ p < 1/2) ∧ (0 < w.l ∧ w.l ≤ w.u ∧ w.u < 1/2) ∧
    w.l^2 ≤ 4*p*(1-p)*(1-w.l)^2 ∧ 4*p*(1-p)*(1-w.u)^2 ≤ w.u^2 ∧
    (0 < w.a ∧ w.a < 1/2 ∧ w.u*(1-w.u) ≤ (1/2-w.a)^2) ∧
    (0 < w.b ∧ w.b < 1/2 ∧ (1/2-w.b)^2 ≤ w.l*(1-w.l)) ∧
    w.c < 1/2 ∧ w.u ≤ 2*w.c*(1-w.c) ∧
    w.lo ≤ -w.left.cost w.a ∧ w.right.cost w.b ≤ w.hi ∧
    0 < w.lo ∧ r-1/2000000 < w.lo ∧ w.hi < r+1/2000000 ∧
    w.hi < lnLo-w.crit.cost w.c ∧ lnHi+w.ex.cost w.l < w.lo)

structure Valid (w : Window) (p r : ℝ) : Prop where
  hp : 0 < p ∧ p < 1/2
  hd : 0 < (w.l:ℝ) ∧ (w.l:ℝ) ≤ w.u ∧ (w.u:ℝ) < 1/2
  shell : (w.l:ℝ) ≤ shellDistance p ∧ shellDistance p ≤ w.u
  lower : (w.lo:ℝ) ≤ lpOne p
  upper : lpOne p ≤ (w.hi:ℝ)
  pos : 0 < lpOne p
  rounded : r-1/2000000 < lpOne p ∧ lpOne p < r+1/2000000
  interval : expurgatedRate p < lpOne p ∧ lpOne p < criticalRate p

theorem valid {w : Window} {p r : ℚ} (h : w.check p r = true) : w.Valid p r := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hl⟩,hp,hd,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hpos,hr₁,hr₂,hcrit,hex⟩ := h
  have hp' : 0 < (p:ℝ) ∧ (p:ℝ) < 1/2 := by rw [← halfQ_cast]; exact_mod_cast hp
  have hd' : 0 < (w.l:ℝ) ∧ (w.l:ℝ) ≤ w.u ∧ (w.u:ℝ) < 1/2 := by rw [← halfQ_cast]; exact_mod_cast hd
  have hs := shell_bounds hp' hd' (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have hg := argument_bounds (a:=w.a) (b:=w.b) hs hd' (by rw [← halfQ_cast]; exact_mod_cast h₃) (by rw [← halfQ_cast]; exact_mod_cast h₄)
  have ht := critical_upper (c:=w.c) hp' hs.2 (by rw [← halfQ_cast]; exact_mod_cast h₅) (by exact_mod_cast h₆)
  have ha' : 0 < (w.a:ℝ) := by exact_mod_cast h₃.1
  have hb' : (w.b:ℝ) < 1/2 := by rw [← halfQ_cast]; exact_mod_cast h₄.2.1
  have hlo : (w.lo:ℝ) ≤ lpOne p :=
    (show (w.lo:ℝ) ≤ -(w.left.cost w.a:ℝ) by exact_mod_cast h₇).trans
      ((TwoLogs.entropy_lo ha).trans (h_mono ha'.le hg.1 (hg.2.trans hb'.le)))
  have hhi : lpOne p ≤ (w.hi:ℝ) :=
    (h_mono (ha'.le.trans hg.1) hg.2 hb'.le).trans
      ((TwoLogs.entropy_hi hb).trans (by exact_mod_cast h₈))
  refine ⟨hp',hd',hs,hlo,hhi,lt_of_lt_of_le (by exact_mod_cast hpos) hlo,
    ⟨lt_of_lt_of_le (by rw [← radiusQ_cast]; exact_mod_cast hr₁) hlo,lt_of_le_of_lt hhi (by rw [← radiusQ_cast]; exact_mod_cast hr₂)⟩,?_,?_⟩
  · have hi : (lnHi:ℝ) + w.ex.cost w.l < (w.lo:ℝ) := by exact_mod_cast hex
    have hw := h_mono hd'.1.le hs.1 (hs.2.trans hd'.2.2.le)
    unfold expurgatedRate
    linarith only [hi,hw,TwoLogs.entropy_lo hl,ln_bounds.2,hlo]
  · have hi : (w.hi:ℝ) < (lnLo:ℝ) - w.crit.cost w.c := by exact_mod_cast hcrit
    have hw := h_mono (critical_parameters hp').1.le ht (by rw [← halfQ_cast]; exact_mod_cast h₅.le)
    unfold criticalRate
    linarith only [hi,hw,TwoLogs.entropy_hi hc,ln_bounds.1,hhi]

end Window

end
open Lean Elab Command in
run_cmd do
  for result in #[``ln_bounds,``halfQ_cast,``radiusQ_cast,``Window.valid] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
