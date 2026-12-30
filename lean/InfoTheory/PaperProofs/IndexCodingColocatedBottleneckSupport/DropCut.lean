import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.AuditCut
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Chunks
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

open Chunks
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {G p q} {F : Wire (size G p q) n t M} {S : Finset (Inputs n M)}

/-- Drop the audit bundle of receiver i. All other source symbols are
recoverable from their own bundles, and i never requests itself as side information. -/
theorem drop_cut (h : Reliable (dag G p q) F S) (i : Fin n) :
    S.card ≤ 2^(t*(p+q*(n-1))) := by
  let ψ : Inputs n M → (Fin p → Fin (2^t)) × (Others i → Fin q → Fin (2^t)) :=
    fun x => (signal G p q F none x, fun j => signal G p q F (some j.val) x)
  have hi : Set.InjOn ψ ↑S := by
    intro x hx y hy he
    have ho (j : Fin n) (hj : j ≠ i) :
        signal G p q F (some j) x = signal G p q F (some j) y :=
      congrFun (congrArg Prod.snd he) ⟨j,hj⟩
    funext j
    by_cases hj : j = i
    · subst j
      exact (audited h).indexSink i x hx y hy (congrArg Prod.fst he)
        fun k hk => ho k (fun e => G.irrefl i (e ▸ hk))
    exact (audited h).privateSink j x hx y hy (ho j hj)
  rw [← card_image_iff.mpr hi]
  apply (card_le_univ _).trans_eq
  simp [others_card,pow_mul,pow_add]

theorem drop_rate (hn : 0 < n) {R : ℝ} (h : IsAsympAchievable (dag G p q) R) :
    R ≤ ((p:ℝ) + (↑(n-1:ℕ):ℝ)*q)/n := by
  obtain ⟨L,_,hh⟩ := reliable_half h
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
  apply slope_bound (c := 1+(n:ℝ)) L
  intro t ht
  obtain ⟨F,S,hf,hs⟩ := hh t ht
  have hm := msg_pos t R
  have he := hs.trans (Nat.mul_le_mul_left _ (drop_cut hf ⟨0,hn⟩))
  rw [mul_comm 2,← pow_succ] at he
  have hc : (msgCount t R:ℝ)^n ≤ (2:ℝ)^(t*(p+q*(n-1))+1) := by exact_mod_cast he
  have hl := log2_le_log2 (by positivity) hc
  rw [bits_power,log2_two_pow] at hl
  push_cast at hl
  linarith [mul_le_mul_of_nonneg_left (msg_lower t R).le (Nat.cast_nonneg (α := ℝ) n)]
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.drop_cut, ``Pipe.drop_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
