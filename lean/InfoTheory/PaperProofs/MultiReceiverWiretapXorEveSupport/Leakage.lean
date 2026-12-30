import InfoTheory.Bridge.ChannelCoding

/-! Eve's leakage for independent sub-blocks conditioned on the same message.
The output alphabet can be a common padded space for sub-blocks of unequal length. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
open Finset InfoTheory.Bridge

-- Dependent-output versions of the tensorization lemmas in Bridge.ChannelCoding.
theorem depSubadd (n : ℕ) {α : Fin n → Type} [∀ i, Fintype (α i)] (P : ProbDist (∀ i, α i)) :
    shannonEntropy P ≤ ∑ i : Fin n, shannonEntropy (P.map (fun x => x i)) := by
  induction n with
  | zero =>
    have hcard : Fintype.card (∀ i, α i) = 1 := Fintype.card_unique
    have hle := shannonEntropy_le_log2_card P
    rw [hcard] at hle
    simp only [Nat.cast_one, log2, Real.log_one, zero_div] at hle
    simpa using hle
  | succ n ih =>
    classical
    let e := (Fin.consEquiv α).symm
    have heq : shannonEntropy P = shannonEntropy (P.map e) := (shannonEntropy_map_equiv e P).symm
    have hsub := shannonEntropy_subadd (P.map e)
    have hfst : (P.map e).fst = P.map (fun x => x 0) := by
      unfold ProbDist.fst ProbDist.map
      congr; funext a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (Fin.tail x)]
      · simp [e, Fin.consEquiv]
      · intro xs _ hne
        simp [e, Fin.consEquiv, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd : (P.map e).snd = P.map (fun x (i : Fin n) => x i.succ) := by
      unfold ProbDist.snd ProbDist.map
      congr; funext xs
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x 0)]
      · simp [e, Fin.consEquiv]
        split_ifs with h k k
        · rfl
        · exact (k h).elim
        · exact (h k).elim
        · rfl
      · intro a _ hne
        simp [e, Fin.consEquiv, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hih := ih (α := fun i => α i.succ) (P.map (fun x (i : Fin n) => x i.succ))
    have hcomp : ∀ i : Fin n,
        (P.map (fun x (j : Fin n) => x j.succ)).map (fun xs => xs i) = P.map (fun x => x i.succ) := by
      intro i
      rw [map_comp_eq]; rfl
    simp_rw [hcomp] at hih
    rw [heq, Fin.sum_univ_succ]
    rw [hfst, hsnd] at hsub
    linarith

/-- Independent product distribution `∏_i Q_i` on `Fin n → β`. -/
def depProd {n : ℕ} {β : Fin n → Type} [∀ i, Fintype (β i)] (Q : ∀ i, ProbDist (β i)) : ProbDist (∀ i, β i) where
  pmf := fun y => ∏ i : Fin n, (Q i).pmf (y i)
  nonneg := fun y => Finset.prod_nonneg fun i _ => (Q i).nonneg (y i)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (Q i).sum_one

/-- **Additivity of Entropy for Independent Product Distributions**:
    `H(∏_i Q_i) = ∑_i H(Q_i)`. -/
theorem shannonEntropy_depProd (n : ℕ) {β : Fin n → Type} [∀ i, Fintype (β i)] (Q : ∀ i, ProbDist (β i)) :
    shannonEntropy (depProd Q) = ∑ i : Fin n, shannonEntropy (Q i) := by
  induction n with
  | zero =>
    have hcard : Fintype.card (∀ i, β i) = 1 := Fintype.card_unique
    have hle := shannonEntropy_le_log2_card (depProd Q)
    have hge := shannonEntropy_nonneg (depProd Q)
    rw [hcard] at hle
    simp only [Nat.cast_one, log2, Real.log_one, zero_div] at hle
    simp [le_antisymm hle hge]
  | succ n ih =>
    classical
    let e := (Fin.consEquiv β).symm
    have hmap : (depProd Q).map e = (Q 0).prod (depProd (β := fun i => β i.succ) (fun i => Q i.succ)) := by
      unfold ProbDist.map ProbDist.prod depProd
      congr; funext ⟨b, ys⟩
      rw [Finset.sum_eq_single (e.symm (b, ys))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        rw [Fin.prod_univ_succ]
        simp [e, Fin.consEquiv]
      · intro y _ hne
        have : e y ≠ (b, ys) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← shannonEntropy_map_equiv e (depProd Q), hmap, shannonEntropy_prod,
      ih (β := fun i => β i.succ) (fun i => Q i.succ), Fin.sum_univ_succ]

variable {M : Type} [Fintype M] {n : ℕ} {Z : Fin n → Type} [∀ i, Fintype (Z i)]
variable (P : ProbDist M) (V : ∀ i, DMC M (Z i)) (W : DMC M (∀ i, Z i))
  (hp : ∀ x y, W.trans x y = ∏ j, (V j).trans x (y j))

include hp

-- Coordinate marginal calculation adapted from Bridge.dmcPower_output_coord_marginal.
theorem subblock_marginal (i : Fin n) :
    ((W.joint P).snd.map fun y => y i) = ((V i).joint P).snd := by
  classical
  unfold ProbDist.map ProbDist.snd DMC.joint
  congr; funext b; dsimp only
  simp_rw [hp]
  have hpush : ∀ y : ∀ i, Z i,
      (if y i = b then ∑ x : M, P.pmf x * ∏ j, (V j).trans x (y j) else 0) =
        ∑ x : M, if y i = b then P.pmf x * ∏ j, (V j).trans x (y j) else 0 :=
    fun y => by split_ifs <;> simp
  simp_rw [hpush]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let F : ∀ i, Z i → ℝ := fun j z =>
    if h : j = i then (if (h ▸ z : Z i) = b then (V j).trans x z else 0) else (V j).trans x z
  have hfun (y : ∀ i, Z i) :
      (if y i = b then P.pmf x * ∏ j, (V j).trans x (y j) else 0) =
        P.pmf x * ∏ j, F j (y j) := by
    conv_rhs => rw [← mul_prod_erase univ (fun j => F j (y j)) (mem_univ i)]
    have hrest : ∏ j ∈ univ.erase i, F j (y j) =
        ∏ j ∈ univ.erase i, (V j).trans x (y j) :=
      prod_congr rfl fun j hj => by simp [F, (mem_erase.mp hj).1]
    rw [hrest]
    by_cases hy : y i = b
    · simp only [hy, ↓reduceIte,↓reduceDIte, F]
      rw [← mul_prod_erase univ (fun j => (V j).trans x (y j)) (mem_univ i), hy]
    simp [F, hy]
  simp_rw [hfun, ← mul_sum, ← Fintype.prod_sum F]
  congr 1
  rw [← mul_prod_erase univ (fun j => ∑ z, F j z) (mem_univ i)]
  have hi : ∑ z, F i z = (V i).trans x b := by simp [F]
  have hrest : ∏ j ∈ univ.erase i, (∑ z, F j z) = 1 :=
    prod_eq_one fun j hj => by
      simp [F,(mem_erase.mp hj).1,(V j).sum_one]
  rw [hi,hrest,mul_one]

theorem leakage_subadd :
    mutualInfo (W.joint P) ≤ ∑ i, mutualInfo ((V i).joint P) := by
  have h := depSubadd n (W.joint P).snd
  simp_rw [subblock_marginal P V W hp] at h
  have he (m : M) : shannonEntropy (dmcRow W m) =
      ∑ i, shannonEntropy (dmcRow (V i) m) := by
    have e : dmcRow W m = depProd (β := Z) (fun i => dmcRow (V i) m) := by
      unfold dmcRow depProd
      congr
      exact funext (hp m)
    rw [e,shannonEntropy_depProd]
  simp only [mutualInfo,dmc_joint_fst,dmc_joint_shannonEntropy,he,mul_sum]
  simp only [add_sub_add_left_eq_sub,sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun m i =>
    P.pmf m * shannonEntropy (dmcRow (V i) m))]
  exact sub_le_sub h le_rfl

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
