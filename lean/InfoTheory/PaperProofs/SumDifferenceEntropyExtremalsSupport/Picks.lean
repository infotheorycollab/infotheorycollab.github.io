import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Witness
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Converse
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FullConverse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

def tol (k : ℕ) := 1/((k:ℝ)+1)
theorem tol_pos (k : ℕ) : 0 < tol k := by unfold tol; positivity
theorem tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem Witness.nonempty {s : Bool} {N : ℕ} {ε V W : ℝ} (C : Witness s N ε V W)
    (hn : 0 < N) (hl : 0 < log N) (he : ε < log N) : C.B.Nonempty := by
  by_contra h
  have hz := Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < C.A.card by rwa [C.size])
  have h₁ := C.typical x hx
  simp only [hz,Finset.notMem_empty,not_false_eq_true,Finset.filter_true,C.size] at h₁
  have h₂ := (div_lt_one hl).mpr he
  exact not_lt.mpr h₁ (mul_lt_of_lt_one_left (by exact_mod_cast hn) h₂)

structure Picks (s : Bool) (V W : ℕ → ℝ) where
  N : ℕ → ℕ
  grows : ∀ k, k < N k
  big : ∀ k, tol k < log (N k)
  sets : ∀ k, Witness s (N k) (tol k) (V k) (W k)

theorem picks {s : Bool} {V W : ℕ → ℝ} (h : ∀ k, Achieves s (V k) (W k)) :
    Nonempty (Picks s V W) := by
  have ha (k : ℕ) : ∃ N : ℕ, k < N ∧ tol k < log N ∧
      Nonempty (Witness s N (tol k) (V k) (W k)) := by
    have ht := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (tol k))
    exact ((eventually_gt_atTop k).and (ht.and (h k _ (tol_pos k)))).exists
  choose N hn hl hc using ha
  exact ⟨⟨N,hn,hl,fun k => Classical.choice (hc k)⟩⟩

open Lean in
run_cmd do
  for n in #[``tol, ``tol_pos, ``tol_zero, ``Witness.nonempty, ``picks] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
