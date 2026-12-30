import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LossSplit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Observe
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory InfoTheory.Bridge Real Filter Topology
variable {α β : Type} [Fintype α] [Fintype β]
variable {n m h : ℕ} {ρ q : ℝ}
noncomputable section

/-- A test can depend on a randomized encoder's full label. Its prior average
    need only be subnormalized at each observation, including impossible ones. -/
theorem decoder_bound (P : ProbDist α) (W : DMC (Word n) β) (f : α → Word n)
    (g : α → β → ℝ) (hp : ∀ i y, 0 < g i y) (hu : ∀ y, ∑ i, P.pmf i * g i y ≤ 1) :
    (∑ i, P.pmf i * ∑ y, W.trans (f i) y * log (g i y)) ≤
      W.mutualInfo (P.map f) * log 2 := by
  let m := (W.joint (P.map f)).snd
  have hm (y) : m.pmf y = ∑ i, P.pmf i * W.trans (f i) y :=
    (sum_pmf_mul_comp P f (fun x => W.trans x y)).symm
  have hb (i : α) (y : β) :
      P.pmf i * (W.trans (f i) y * log (g i y)) ≤
      P.pmf i * (W.trans (f i) y * (log (W.trans (f i) y) - log (m.pmf y))) +
        m.pmf y * (P.pmf i * g i y) - P.pmf i * W.trans (f i) y := by
    rcases (P.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    rcases (W.nonneg (f i) y).eq_or_lt with ht|ht
    · simp only [← ht,zero_mul,mul_zero,zero_add,sub_zero]
      exact mul_nonneg (m.nonneg _) (mul_nonneg hi.le (hp i y).le)
    have hy : 0 < m.pmf y := by
      rw [hm]
      exact lt_of_lt_of_le (mul_pos hi ht) (Finset.single_le_sum
        (fun j _ => mul_nonneg (P.nonneg _) (W.nonneg _ _)) (Finset.mem_univ i))
    have hg := Real.log_le_sub_one_of_pos (div_pos (mul_pos hy (hp i y)) ht)
    rw [log_div (mul_pos hy (hp i y)).ne' ht.ne',log_mul hy.ne' (hp i y).ne',
      div_sub_one ht.ne',le_div_iff₀ ht] at hg
    linarith only [mul_le_mul_of_nonneg_left hg hi.le]
  rw [info_nats,← sum_pmf_mul_comp]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i y =>
    P.pmf i * (W.trans (f i) y * (log (W.trans (f i) y) - log (m.pmf y))))]
  apply Finset.sum_le_sum
  intro y _
  refine (Finset.sum_le_sum (fun i _ => hb i y)).trans ?_
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← hm]
  linarith only [mul_le_of_le_one_right (m.nonneg y) (hu y)]

structure Decoder (P : ProbDist α) (h : ℕ) where
  eval : α → List Bool → ℝ
  pos : ∀ i y, 0 < eval i y
  total : ∀ y, ∑ i, P.pmf i * eval i y ≤ 1
  skip : ∀ i y z, y.drop h = z.drop h → eval i y = eval i z

def report (G : α → List Bool → ℝ) (h : ℕ) (i : α) (y : List Bool) :=
  ∑ r : Fin h, log (G i (List.replicate r.val false ++ y))

def gain (hr : ρ ∈ Interior) (hq : q ∈ Interior) (P : ProbDist α) (f : α → Word n)
    (g : α → List Bool → ℝ) :=
  ∑ i, P.pmf i * observe hr hq (f i) (g i)

theorem report_bound (hr : ρ ∈ Interior) (hq : q ∈ Interior)
    (P : ProbDist α) (f : α → Word n) (D : Decoder P h) :
    gain hr hq P f (report D.eval h) ≤ h*((channel hr hq n).capacity * log 2) := by
  have hc := mul_le_mul_of_nonneg_right
    (dmc_mutualInfo_le_capacity (channel hr hq n) (P.map f))
    (log_pos (by norm_num : (1:ℝ) < 2)).le
  let g (r : Fin h) (i : α) (y : Output n) := D.eval i (List.replicate r.val false ++ unpack y)
  have hb (r : Fin h) := (decoder_bound P (channel hr hq n) f (g r)
    (fun i y => D.pos i _) (fun y => D.total _)).trans hc
  have he := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hb r)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_comm] at he
  simp only [← Finset.mul_sum] at he
  refine le_trans (le_of_eq ?_) he
  apply Finset.sum_congr rfl
  intro i _
  unfold observe report
  rw [Finset.sum_comm (f := fun r y => (channel hr hq n).trans (f i) y * log (g r i y))]
  simp only [Finset.mul_sum,g]

end

run_cmd do
  for result in #[``decoder_bound, ``report_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
