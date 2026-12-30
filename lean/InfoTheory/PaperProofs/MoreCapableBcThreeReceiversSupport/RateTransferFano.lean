import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferJoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]


open InfoTheory.Problems.MoreCapableBcThreeReceivers

lemma cap_positive (A : DMC X Y) (B : DMC X Z) (C : DMC X T)
    {r : Rate} (hr : r ∈ capacity A B C) : Positive r := by
  have hc : IsClosed {q : Rate | Positive q} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))
  exact closure_minimal (t := {q : Rate | Positive q}) (s := {q : Rate | IsBC3Achievable (product A B C) q.1 q.2.1 q.2.2})
    (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) hc hr

lemma small_error (r : Rate) (hr : Positive r) {ε : ℝ} (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e*r.1 ≤ ε/4 ∧ e*r.2.1 ≤ ε/4 ∧ e*r.2.2 ≤ ε/4 := by
  obtain ⟨h₁,h₂,h₃⟩ := hr
  let s := 1+r.1+r.2.1+r.2.2
  have hs : 0 < s := by unfold s;linarith
  let e := ε/4/s
  have ep : 0 < e := by unfold e;positivity
  have h : e*s = ε/4 := div_mul_cancel₀ _ hs.ne'
  have k {z : ℝ} (hz : z ≤ s) := (mul_le_mul_of_nonneg_left hz ep.le).trans_eq h
  exact ⟨e,ep,k (by unfold s;linarith),k (by unfold s;linarith),k (by unfold s;linarith)⟩

/-- Simultaneous genie-aided Fano bounds for all permutations, using the same block input law.
The rate slack covers both the integer message-size rounding and approximation by achievable rates. -/
theorem fano (A : DMC X Y) (B : DMC X Z) (C : DMC X T) : Fano A B C := by
  intro r hr
  refine ⟨cap_positive A B C hr,?_⟩
  intro ε hε
  change r ∈ closure {q : Rate | IsBC3Achievable (product A B C) q.1 q.2.1 q.2.2} at hr
  obtain ⟨s,⟨h₁,h₂,h₃,hs⟩,hd⟩ := Metric.mem_closure_iff.mp hr (ε/2) (by positivity)
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,Real.dist_eq,Real.dist_eq,Real.dist_eq] at hd
  obtain ⟨e,he,he₁,he₂,he₃⟩ := small_error s ⟨h₁,h₂,h₃⟩ hε
  obtain ⟨N,hN⟩ := hs e he
  obtain ⟨k,hk⟩ := exists_nat_gt (8/ε)
  let n := N+k+1
  have hn : 8 ≤ (n:ℝ)*ε := (div_le_iff₀ hε).mp
    (hk.le.trans (by exact_mod_cast (show k ≤ n by unfold n;omega)))
  let : NeZero (size n s.1) := ⟨(size_pos _ _).ne'⟩
  let : NeZero (size n s.2.1) := ⟨(size_pos _ _).ne'⟩
  let : NeZero (size n s.2.2) := ⟨(size_pos _ _).ne'⟩
  obtain ⟨enc,d₁,d₂,d₃,h⟩ := hN n (by unfold n;omega)
  refine ⟨n,by unfold n;omega,_,orders_of_error A B C
    (M:=Fin (size n s.1)) (N:=Fin (size n s.2.1)) (K:=Fin (size n s.2.2)) enc d₁ d₂ d₃
    (safe_size h₁ he.le he₁ hn (abs_lt.mp hd.1).2.le)
    (safe_size h₂ he.le he₂ hn (abs_lt.mp hd.2.1).2.le)
    (safe_size h₃ he.le he₃ hn (abs_lt.mp hd.2.2).2.le) ?_⟩
  rw [mean3_formula]
  simp only [Fintype.card_fin]
  refine le_trans (le_of_eq ?_) h
  refine congrArg (fun z : ℝ => (1 / ((size n s.1 * size n s.2.1 * size n s.2.2 : ℕ) : ℝ)) * z) ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  unfold event error
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> first | rfl | tauto

open Lean in
run_cmd do
  for n in #[``cap_positive, ``small_error, ``fano] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
