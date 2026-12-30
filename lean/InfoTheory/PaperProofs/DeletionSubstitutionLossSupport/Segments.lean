import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LossSplit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Middle

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory InfoTheory.Bridge
variable {n m k : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

theorem paired_map (P : ProbDist α) (f : α → β) (g : α → γ) :
    (P.map (fun x => (f x,g x))).fst = P.map f ∧
    (P.map (fun x => (f x,g x))).snd = P.map g := by
  classical
  constructor
  · unfold ProbDist.fst ProbDist.map
    congr
    funext b
    dsimp only
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : f x = b <;> simp [h]
  unfold ProbDist.snd ProbDist.map
  congr
  funext c
  dsimp only
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : g x = c <;> simp [h]

theorem glue_loss (P : ProbDist α) (f : α → Word n) (g : α → Word m) :
    blockLoss hr hq (P.map f) + blockLoss hr hq (P.map g) ≤
      blockLoss hr hq (P.map (fun x => Fin.append (f x) (g x))) := by
  let U := channel hr hq n
  let V := channel hr hq m
  let W := channel hr hq (n+m)
  let F := fun x => Fin.append (f x) (g x)
  let G := fun x => (f x,g x)
  have hm := post_MI (dmcPrecomp (parallel U V) G) (dmcPrecomp W F)
    (fun z => concatenate z.1 z.2) (fun x => split_row hr hq (f x) (g x)) P
  unfold DMC.mutualInfo at hm
  rw [dmcPrecomp_mutualInfo_eq,dmcPrecomp_mutualInfo_eq] at hm
  have he := hm.trans (parallel_MI U V (P.map G))
  rw [(paired_map P f g).1,(paired_map P f g).2] at he
  unfold blockLoss DMC.mutualInfo
  rw [Nat.cast_add]
  unfold U V W F DMC.mutualInfo at he
  linarith [mul_le_mul_of_nonneg_right he (log_pos (by norm_num : (1:ℝ) < 2)).le]

def segment (a m : ℕ) (x : Word n) : Word m := fun i => bit x (a+i.val)

theorem segment_append (a m k : ℕ) (x : Word n) :
    segment a (m+k) x = Fin.append (segment a m x) (segment (a+m) k x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  rw [Fin.append_right]
  simp [segment,Nat.add_assoc]

theorem segment_self (x : Word n) : segment 0 n x = x := by
  funext i
  simp [segment,bit]

noncomputable def segLoss (P : ProbDist (Word n)) (a m : ℕ) :=
  blockLoss hr hq (P.map (segment a m))

theorem seg_split (P : ProbDist (Word n)) (a m k : ℕ) :
    segLoss hr hq P a m + segLoss hr hq P (a+m) k ≤ segLoss hr hq P a (m+k) := by
  have h := glue_loss hr hq P (segment a m) (segment (a+m) k)
  simp_rw [← segment_append] at h
  exact h

run_cmd do
  for result in #[``paired_map, ``glue_loss, ``segment_append, ``segment_self, ``seg_split] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
