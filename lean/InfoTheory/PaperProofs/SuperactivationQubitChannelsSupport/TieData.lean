import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieState
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieFaithful

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



def amps (b c d : ℝ) : Four → ℝ := ![b+c+d,b,c,d]

def mass (b c d : ℝ) := b*c + (b+c+d)*d

def center (b c d : ℝ) := even (b*c) ((b+c+d)*d)

/-- Up to an overall scale, the diagonal entries of the perturbation in
the Bell basis. All denominators have been cleared. -/
def direction (b c d : ℝ) :=
  odd (mass b c d * (b-c)*(b+c)) (mass b c d * (b+c+2*d)*(b+c))

def score (b c d : ℝ) := odd (2*(b+c+2*d)*(b-c)) (2*(b+c)^2)

def scoreEnv (b c d : ℝ) (i j : Four) : ℝ :=
  ∑ k, score b c d k * (chi k i * chi k j) / 4

def smallScore (b c d : ℝ) : Small :=
  Matrix.of fun i j => (scoreEnv b c d i j : ℂ)

def scale (b c d : ℝ) := (2 * mass b c d)⁻¹

lemma scale_pos {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < scale b c d := by
  unfold scale mass
  positivity

lemma norm_mass {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    2*(scale b c d*(b*c)+scale b c d*((b+c+d)*d))=1 := by
  rw [← mul_add]
  change 2 * (scale b c d * mass b c d) = 1
  have h : 0 < mass b c d := by unfold mass; positivity
  unfold scale
  field_simp

lemma score_ne {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) : 0 < score b c d 1 := by
  simp only [score,odd,Matrix.cons_val_one,Matrix.cons_val_zero]
  positivity

lemma amp_pos {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∀ i, 0 < amps b c d i := by
  intro i
  fin_cases i <;> simp [amps] <;> positivity

lemma data_pos {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∀ i, 0 < center b c d i :=
  even_pos (mul_pos hb hc) (mul_pos (by positivity) hd)

open Lean in
run_cmd do
  for n in #[``scoreEnv, ``smallScore, ``scale_pos, ``norm_mass, ``score_ne, ``amp_pos, ``data_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
