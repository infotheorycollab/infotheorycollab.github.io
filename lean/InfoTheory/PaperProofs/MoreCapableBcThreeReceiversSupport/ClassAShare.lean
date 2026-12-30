import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassASplit
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferShare
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open RateTransfer InfoTheory.Bridge

def timeShare (t : ℝ) (ht : t ∈ Icc 0 1) (p q : Tower X) : Tower X where
  U := p.U ⊕ q.U
  weight := (share t ht p.outer q.outer).weight
  inner := Sum.elim p.inner q.inner

lemma timeShare_outer (t : ℝ) (ht : t ∈ Icc 0 1) (p q : Tower X) :
    (timeShare t ht p q).outer = share t ht p.outer q.outer := by
  have he : (fun i => ((timeShare t ht p q).inner i).mix) =
      (share t ht p.outer q.outer).row := by
    funext i
    change p.U ⊕ q.U at i
    cases i <;> rfl
  change ({U := p.U ⊕ q.U, weight := (share t ht p.outer q.outer).weight, row := fun i => ((timeShare t ht p q).inner i).mix} : Layer X) = _
  exact congrArg (fun r : p.U ⊕ q.U → ProbDist X =>
    ({U := p.U ⊕ q.U, weight := (share t ht p.outer q.outer).weight, row := r} : Layer X)) he

lemma timeShare_avg (t : ℝ) (ht : t ∈ Icc 0 1) (p q : Tower X) (A : DMC X Y) :
    (timeShare t ht p q).avg A = t*p.avg A + (1-t)*q.avg A := by
  refine Eq.trans ?_ (sum_share t ht p.outer q.outer (fun i => (p.inner i).avg A)
    (fun i => (q.inner i).avg A))
  unfold Tower.avg
  refine Finset.sum_congr rfl fun i _ => ?_
  change p.U ⊕ q.U at i
  cases i <;> rfl

lemma timeShare_middle (t : ℝ) (ht : t ∈ Icc 0 1) (p q : Tower X) (B : DMC X Z) :
    (timeShare t ht p q).middle B = t*p.middle B + (1-t)*q.middle B := by
  rw [Tower.middle,timeShare_outer,share_avg,timeShare_avg,Tower.middle,Tower.middle]
  ring

lemma timeShare_profile (t : ℝ) (ht : t ∈ Icc 0 1) (p q : Tower X)
    (A : DMC X Y) (B : DMC X Z) (C : DMC X T) (s : Bool) (i : Fin 5) :
    t*profile A B C s p i + (1-t)*profile A B C s q i ≤
      profile A B C s (timeShare t ht p q) i := by
  have h := share_info t ht p.outer q.outer C
  have h' := share_mi t ht p.outer q.outer A
  cases s <;> fin_cases i <;>
    simp [profile,timeShare_outer,timeShare_middle,timeShare_avg,share_avg] <;> linarith

lemma zero_mi (A : DMC X Y) (P : ProbDist (Fin 0 → X)) :
    (A.power 0).mutualInfo P = 0 := by
  refine le_antisymm ?_ (Known.dmc_mutualInfo_nonneg _ _)
  simpa [DMC.mutualInfo] using dmcPower_mutualInfo_le_sum A 0 P

lemma zero_profile (A : DMC X Y) (B : DMC X Z) (C : DMC X T) (s : Bool)
    (p : Tower (Fin 0 → X)) (i : Fin 5) :
    profile (A.power 0) (B.power 0) (C.power 0) s p i = 0 := by
  fin_cases i <;> simp [profile,Tower.middle,Layer.info,Tower.avg,Layer.avg,zero_mi]

theorem single_letter {A : DMC X Y} {B : DMC X Z} {C : DMC X T} {W : DMC X V}
    (s : Bool) (hB : Degrades B W) (hC : LN W C) (hA : s = true → LN A W)
    (n : ℕ) (hn : 0 < n) (l : Tower (Fin n → X)) :
    ∃ u : Tower X, ∀ i, profile (A.power n) (B.power n) (C.power n) s l i ≤
      (n:ℝ) * profile A B C s u i := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,v,h⟩ := split_succ s hB hC hA n l
    by_cases h₀ : n = 0
    · subst n
      refine ⟨u,fun i => ?_⟩
      simpa only [zero_profile,add_zero,zero_add,Nat.cast_one,one_mul] using h i
    obtain ⟨q,hq⟩ := ih (Nat.pos_of_ne_zero h₀) v
    let t := 1/((n:ℝ)+1)
    have ht : t ∈ Icc (0:ℝ) 1 := by
      unfold t
      exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by simp)⟩
    refine ⟨timeShare t ht u q,fun i => ?_⟩
    rw [Nat.cast_succ]
    refine (h i).trans ((add_le_add le_rfl (hq i)).trans ?_)
    have he (x y : ℝ) : x+n*y = ((n:ℝ)+1)*(t*x + (1-t)*y) := by
      unfold t
      field_simp
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (timeShare_profile t ht _ _ _ _ _ _ _) (by positivity)

open Lean in
run_cmd do
  for n in #[``timeShare, ``timeShare_outer, ``timeShare_avg, ``timeShare_middle, ``timeShare_profile, ``zero_mi, ``zero_profile, ``single_letter] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
