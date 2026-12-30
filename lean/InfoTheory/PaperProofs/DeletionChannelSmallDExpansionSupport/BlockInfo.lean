import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FiniteRate

/-! Block inputs specified by an arbitrary list of cylinder weights.
Only this length's weights are used. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

def Good (p : Law) (n : ℕ) : Prop :=
  (∀ x : Word n, 0 ≤ p (List.ofFn x)) ∧ ∑ x : Word n, p (List.ofFn x) = 1

def mixture (p : Law) (d : ℝ) (n : ℕ) (y : List Bool) :=
  ∑ x : Word n, p (List.ofFn x) * deletionProb d (List.ofFn x) y

def cost (d : ℝ) (q : Law) (x : List Bool) :=
  traces d x (fun y => log (deletionProb d x y) - log (q y))

def info (p : Law) (d : ℝ) (n : ℕ) :=
  ∑ x : Word n, p (List.ofFn x) * cost d (mixture p d n) (List.ofFn x)

variable {d : ℝ} {p : Law} {n : ℕ} (hd : 0 ≤ d) (hu : d < 1)

def dist (hp : Good p n) : ProbDist (Word n) := ⟨fun x => p (List.ofFn x),hp.1,hp.2⟩

include hd hu

theorem kernel_nonneg (x y : List Bool) : 0 ≤ deletionProb d x y := by
  rw [kernel_raw]
  have : 0 < 1-d := sub_pos.mpr hu
  positivity

theorem kernel_total (x : List Bool) (hx : x.length ≤ n) :
    ∑ y : Out n, deletionProb d x (wordOf y) = 1 := by
  simpa [traces_const] using (trace_eq_sum hd hu.le x hx (fun _ => 1)).symm

theorem mix_nonneg (hp : Good p n) (y : List Bool) : 0 ≤ mixture p d n y :=
  sum_nonneg fun x _ => mul_nonneg (hp.1 x) (kernel_nonneg hd hu _ _)

theorem mix_total (hp : Good p n) :
    ∑ y : Out n, mixture p d n (wordOf y) = 1 := by
  unfold mixture
  rw [sum_comm]
  simp only [← mul_sum,kernel_total hd hu _ (by simp : (List.ofFn (_ : Word n)).length ≤ n),
    mul_one,hp.2]

theorem info_eq (hp : Good p n) :
    info p d n = deletionChannelMI d n (dist hp) * log 2 := by
  let q := mixture p d n
  have hout : (∑ y : Out n, negPLogP (q (wordOf y))) * log 2 =
      ∑ x : Word n, p (List.ofFn x) * ∑ y : Out n,
        -(deletionProb d (List.ofFn x) (wordOf y) * log (q (wordOf y))) := by
    rw [sum_mul]
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Word n)))]
    apply sum_congr rfl
    intro y _
    rw [nats (mix_nonneg hd hu hp _)]
    simp only [mul_neg,← mul_assoc,sum_neg_distrib,← sum_mul,neg_mul]
    rfl
  change _ = ((∑ y : Out n, negPLogP (q (wordOf y))) - ∑ x : Word n,
    p (List.ofFn x) * ∑ y : Out n, negPLogP (deletionProb d (List.ofFn x) (wordOf y))) * log 2
  rw [sub_mul,hout,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [cost,trace_eq_sum hd hu.le _ (by simp : (List.ofFn x).length ≤ n),mul_assoc (p _),
    ← mul_sub,sum_mul,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [nats (kernel_nonneg hd hu _ _)]
  unfold q
  ring

open Lean in
run_cmd do
  for nm in #[``kernel_nonneg,``kernel_total,``mix_nonneg,``mix_total,``info_eq] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
