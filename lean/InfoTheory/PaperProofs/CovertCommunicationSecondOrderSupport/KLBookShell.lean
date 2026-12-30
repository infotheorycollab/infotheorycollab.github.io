import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookMGF

/-! Expected KL for iid constant-weight books, at the finite quadratic
threshold with explicit cubic correction and smoothing slack. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

variable {w L : ℕ}

def klBook_raw (W : DMC Bool Z) (hL : 0 < L) (X : Fin L → ShellWord n w) :
    ProbDist (Fin n → Z) :=
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  mixtureDist ProbDist.uniform (fun i => trueWordLaw (keylessRows W (X i)))

theorem klBook_shell (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z) :
    let D := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    ∃ b > 0, ∀ {n w L : ℕ} (hwn : w ≤ n) (hL : 0 < L) {t η : ℝ},
      0 < t → t ≤ 1 → t*b ≤ 1 → 0 < η →
      w*D + w*V*t + w*t^2*b^3 - log η ≤ log L →
      let N := iidDist (dmcRow W false) n
      let F := binaryShell (dmcRow W false) (dmcRow W true) hwn
      (∑ X, klNats (klBook_raw W hL (w := w) (n := n) X) N) /
          Fintype.card (Fin L → ShellWord n w) ≤
        klNats F N + η + exp (-(w*V*t^2)/2)/t := by
  intro D V
  obtain ⟨b,hb,hmgf⟩ := klBook_wordMGF W hw
  refine ⟨b,hb,?_⟩
  intro n w L hwn hL t η ht ht' htb hη hsz N F
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr
    (show w ≤ (univ : Finset (Fin n)).card by simpa using hwn)
  let X₀ : ShellWord n w := ⟨S,hS⟩
  letI : Nonempty (ShellWord n w) := ⟨X₀⟩
  let Q := fun X : ShellWord n w => trueWordLaw (keylessRows W X)
  let P := (ProbDist.uniform : ProbDist (ShellWord n w))
  have hF : mixtureDist P Q = F := by
    have hext (A B : ProbDist (Fin n → Z)) (h : A.pmf = B.pmf) : A = B := by
      cases A; cases B; congr
    apply hext
    funext z
    simp only [mixtureDist,P,ProbDist.uniform]
    rw [← mul_sum,one_div,inv_mul_eq_div,← keylessSupport_mean X₀ (fun X => (Q X).pmf z)]
    have hh := congrFun (keylessRows_average W hwn X₀) z
    change (∑ σ : Equiv.Perm (Fin n), (trueWordLaw (keylessRows W X₀ ∘ σ)).pmf z) /
      Fintype.card (Equiv.Perm (Fin n)) = F.pmf z at hh
    simp_rw [keylessRow_eq] at hh
    exact hh
  have hC (X : ShellWord n w) :
      (∑ z, (Q X).pmf z * exp (t*(log ((Q X).pmf z/N.pmf z)-log L-log η))) ≤
        exp (-(w*V*t^2)/2) := by
    simp_rw [sub_sub]
    apply le_trans (hmgf X t (log L+log η) ht.le htb)
    apply exp_le_exp.mpr
    change w*(t^2/2*V+(t*b)^3)+t*(w*D-(log L+log η)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hsz ht.le]
  have hn (z) : 0 < N.pmf z := by
    change 0 < ∏ i, W.trans false (z i)
    exact prod_pos fun _ _ => hw _
  have he := klBook_expectation P Q N hn hL hη ht ht' hC
  rw [hF] at he
  have hu (X : Fin L → ShellWord n w) : (iidDist P L).pmf X =
      1 / (Fintype.card (Fin L → ShellWord n w):ℝ) := by simp [P,iidDist,ProbDist.uniform]
  simp only [finiteMean,hu,one_div,inv_mul_eq_div,← sum_div] at he
  exact he

end
open Lean in
run_cmd do
  for decl in [``klBook_raw,
      ``klBook_shell] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
