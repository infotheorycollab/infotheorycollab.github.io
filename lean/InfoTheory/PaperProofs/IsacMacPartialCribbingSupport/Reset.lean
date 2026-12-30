import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TimeCriteria
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Thinning Decode
open scoped Classical
namespace Strategy

/-- Memoryless reset at a fixed boundary. A strategy can ignore the
first segment's echoes in the second segment, and the reconstruction
rules can be applied separately. Only output marginals are needed. -/
structure Reset (E F G : Experiment) (m n : ℕ) where
  k : E.K → F.K → G.K
  l : E.L → F.L → G.L
  a : E.A → F.A → G.A
  b : E.B → F.B → G.B
  fst : G.Y → E.Y
  snd : G.Y → F.Y
  h₁ : ∀ i j x y, (G.W (k i j,l x y)).map fst = E.W (i,x)
  h₂ : ∀ i j x y, (G.W (k i j,l x y)).map snd = F.W (j,y)
  dl : ∀ i j x y u v, G.left (k i j) (l x y) (a u v) =
    (m*E.left i x u + n*F.left j y v)/(m+n:ℕ)
  dr : ∀ i j x y u v, G.right (l x y) (k i j) (b u v) =
    (m*E.right x i u + n*F.right y j v)/(m+n:ℕ)

def limited (E : Experiment) (B : ℝ) :=
  1 ≤ B ∧ (∀ i j a, E.left i j a ∈ Set.Icc 0 B) ∧ (∀ i j b, E.right i j b ∈ Set.Icc 0 B)

namespace MatrixCode
variable {A D : Type} {E : Experiment} (C : MatrixCode E A D)

theorem bounded [Fintype A] [Fintype D] {B : ℝ} (h : limited E B) (i : Fin 3) (x : A) (y : D) :
    C.costs i x y ∈ Set.Icc 0 B := by
  fin_cases i
  · refine ⟨C.err_nonneg x y,le_trans ?_ h.1⟩
    refine le_trans (b := ∑ z, (E.W (C.u x,C.v y)).pmf z) (sum_le_sum fun z _ => ?_)
      (E.W _).sum_one.le
    apply mul_le_of_le_one_right ((E.W _).nonneg _)
    unfold miss
    split <;> norm_num
  · exact h.2.1 _ _ _
  · exact h.2.2 _ _ _

theorem unpack {n : ℕ} {r s d e p : ℝ} (h : E.realizes n r s d e p) :
    ∃ T : MatrixCode E (Mail r n) (Mail s n),
      matrix T.err = p ∧ matrix T.left ≤ d ∧ matrix T.right ≤ e := by
  obtain ⟨_,u,v,f,a,b,hp,hd,he⟩ := h
  rw [uniform_mistake] at hp
  rw [uniform_risk] at hd he
  unfold matrix at he
  rw [avg_swap] at he
  exact ⟨⟨u,v,f,a,b⟩,hp,hd,he⟩
end MatrixCode
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.limited, ``Strategy.MatrixCode.bounded, ``Strategy.MatrixCode.unpack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
