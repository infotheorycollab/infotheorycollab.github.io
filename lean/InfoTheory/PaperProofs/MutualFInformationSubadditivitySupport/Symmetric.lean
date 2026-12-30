import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Skew

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def binaryDiv (f : ℝ → ℝ) (p q : ℝ) := q*f (p/q) + (1-q)*f ((1-p)/(1-q))

def SymmetricBinary (f : ℝ → ℝ) :=
  ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 → binaryDiv f p q = binaryDiv f q p

theorem SymmetricBinary.balance (hs : SymmetricBinary f) {x y : ℝ} (hx : 0 < x)
    (hx' : x < 1) (hy : 1 < y) : (y-1)*skew f x + (1-x)*skew f y = 0 := by
  let q := (y-1)/(y-x)
  have hxy : 0 < y-x := by linarith
  have hq : 0 < q := div_pos (by linarith) hxy
  have hu : q < 1 := (div_lt_one hxy).mpr (by linarith)
  have hq' := sub_pos.mpr hu
  have he : 1-q*x = (1-q)*y := by
    unfold q
    field_simp
    ring
  have h := hs (q*x) q (mul_pos hq hx) (by nlinarith) hq hu
  have inv (a b : ℝ) (ha : 0 < a) : a/(a*b) = b⁻¹ := by
    rw [div_mul_eq_div_div,div_self ha.ne',one_div]
  rw [binaryDiv,binaryDiv,he,mul_div_cancel_left₀ _ hq.ne',
    mul_div_cancel_left₀ _ hq'.ne',inv _ _ hq,inv _ _ hq'] at h
  have e : q*skew f x + (1-q)*skew f y = 0 := by unfold skew;linarith
  have e' : 1-q = (1-x)/(y-x) := by unfold q;field_simp;ring
  rw [e'] at e
  unfold q at e
  field_simp at e
  simpa using e

theorem SymmetricBinary.linear (hs : SymmetricBinary f) : LinearSkew f (skew f 2) := by
  intro x hx
  rcases lt_trichotomy x 1 with e|e|e
  · linarith [hs.balance hx e (show (1:ℝ)<2 by norm_num)]
  · simp [e,skew]
  · have h := hs.balance (show (0:ℝ)<1/2 by norm_num) (by norm_num) e
    have h' := hs.balance (show (0:ℝ)<1/2 by norm_num) (by norm_num)
      (show (1:ℝ)<2 by norm_num)
    linear_combination 2*h - 2*(x-1)*h'

theorem symmetric_failure {z : ℝ} (hs : SymmetricBinary f) (hg : Generator f)
    (hz : Tendsto f (𝓝[>] 0) (𝓝 z)) (hk : 0 < deriv (deriv f) 1) : ¬ Subadd f :=
  fun h => hk.ne' (hs.linear.flat hg h hz)

open Lean in
run_cmd do
  for n in #[``binaryDiv, ``SymmetricBinary, ``SymmetricBinary.balance, ``SymmetricBinary.linear, ``symmetric_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
