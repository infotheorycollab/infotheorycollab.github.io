import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureMask
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureEntropy

/-! Mutual information of a channel which reveals an independent random
mask together with the deterministic projection selected by that mask. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known.Operational Finset
noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def rows (p : α → ProbDist β) : DMC α β where
  trans x := (p x).pmf
  nonneg x := (p x).nonneg
  sum_one x := (p x).sum_one

def reveal (Q : ProbDist β) (f : β → α → γ) : DMC α (β × γ) :=
  rows (fun a => Q.map (fun b => (b,f b a)))

theorem reveal_mi (P : ProbDist α) (Q : ProbDist β) (f : β → α → γ) :
    (reveal Q f).mutualInfo P = ∑ b, Q.pmf b * shannonEntropy (P.map (f b)) := by
  classical
  have he : ((reveal Q f).joint P).snd = (rows (fun b => P.map (f b))).joint Q := by
    apply probDist_eq_of_pmf
    rintro ⟨b,c⟩
    simp only [ProbDist.snd, DMC.joint, reveal, rows, ProbDist.map, Prod.mk.injEq]
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single b]
    · by_cases h : f b a = c <;> simp [h, mul_comm]
    · intro b' _ h
      simp [h]
    · simp
  have hr : ∀ a, shannonEntropy (dmcRow (reveal Q f) a) = shannonEntropy Q :=
    fun a => shannonEntropy_map_of_injective (fun b => (b, f b a))
      (fun _ _ h => congrArg Prod.fst h) Q
  unfold DMC.mutualInfo mutualInfo
  rw [dmc_joint_fst, he, dmc_joint_shannonEntropy, dmc_joint_shannonEntropy]
  simp_rw [hr]
  rw [← sum_mul, P.sum_one, one_mul]
  change shannonEntropy P + (shannonEntropy Q + ∑ b, Q.pmf b * shannonEntropy (P.map (f b))) -
    (shannonEntropy P + shannonEntropy Q) = _
  ring

def maskOf : (n : ℕ) → (Fin n → Bool) → Finset ℕ
  | 0, _ => ∅
  | n+1, m => if m (Fin.last n) then insert n (maskOf n (fun i => m i.castSucc))
              else maskOf n (fun i => m i.castSucc)

theorem maskAvg_iid (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) (f : Finset ℕ → ℝ) :
    maskAvg t n f = ∑ m, (iidDist (ProbDist.bernoulli t ht hu) n).pmf m * f (maskOf n m) := by
  induction n generalizing f with
  | zero => simp [maskAvg, iidDist, maskOf]
  | succ n ih =>
    rw [maskAvg, ih f, ih (fun M => f (insert n M)),
      ← (Fin.snocEquiv fun _ : Fin (n+1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.snocEquiv_apply, iidDist, Fin.prod_univ_castSucc, maskOf,
      Fin.snoc_last, Fin.snoc_castSucc, ProbDist.bernoulli, ite_true, Bool.false_eq_true, ite_false]
    rw [mul_sum, mul_sum, add_comm]
    congr 1 <;> refine sum_congr rfl fun m _ => ?_ <;> ring

/-- The receiver sees the independent erasure pattern and the revealed
values (padded with false on erased coordinates). -/
def bec (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :=
  reveal (iidDist (ProbDist.bernoulli t ht hu) n)
    (fun m => observed (fun i (x : Fin n → Bool) => if h : i < n then x ⟨i,h⟩ else false)
      n (maskOf n m))

theorem bec_mi (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    Real.log 2 * (bec t ht hu n).mutualInfo P =
      maskAvg t n (obsH P (fun i x => if h : i < n then x ⟨i,h⟩ else false) n) := by
  rw [bec, reveal_mi, maskAvg_iid t ht hu, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold obsH
  ring

end
run_cmd do
  for result in #[``reveal_mi, ``maskAvg_iid, ``bec_mi] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
