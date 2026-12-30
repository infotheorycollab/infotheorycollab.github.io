import InfoTheory.Bridge.ChannelCoding
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private theorem laws_eq {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  cases funext h
  rfl

private theorem iid_map {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist A)
    (n : ℕ) (f : A → B) :
    (Bridge.iidDist P n).map (fun z i => f (z i)) = Bridge.iidDist (P.map f) n := by
  classical
  apply laws_eq
  intro y
  unfold ProbDist.map Bridge.iidDist
  dsimp only
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => f (x i)) = y
  · subst y
    simp
  · rw [if_neg h]
    have hex : ∃ i : Fin n, f (x i) ≠ y i := by
      by_contra! hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- A repeated symbol is erased exactly when every copy is erased. -/
def allErased {k : ℕ} (e : Fin k → Bool) : Bool := decide (∀ i, e i = true)

theorem allErased_law {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (k : ℕ) :
    (Bridge.iidDist (ProbDist.bernoulli ε hε hε') k).map allErased =
      ProbDist.bernoulli (ε ^ k) (pow_nonneg hε _) (pow_le_one₀ hε hε') := by
  classical
  have he (a : Bool) : allErased (fun _ : Fin k => true) = true := by simp [allErased]
  have htrue (e : Fin k → Bool) : allErased e = true ↔ e = fun _ => true := by
    simp [allErased, funext_iff]
  let P := (Bridge.iidDist (ProbDist.bernoulli ε hε hε') k).map allErased
  have hP : P.pmf true = ε ^ k := by
    simp [P, ProbDist.map, htrue, Bridge.iidDist, ProbDist.bernoulli]
  have hsum := P.sum_one
  rw [Fintype.sum_bool, hP] at hsum
  apply laws_eq
  intro b
  change P.pmf b = _
  cases b
  · simp [ProbDist.bernoulli]
    linarith
  · exact hP

/-- The listening party can discard some otherwise received symbols using an
independent Bernoulli coin. -/
noncomputable def discardRate (ε a : ℝ) (k : ℕ) : ℝ := (a - ε ^ k) / (1 - ε ^ k)

theorem discardRate_valid {ε a : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) (ha : a ≤ 1)
    {k : ℕ} (hk : 0 < k) (hle : ε ^ k ≤ a) : discardRate ε a k ∈ Set.Icc 0 1 := by
  have hp : 0 < 1 - ε ^ k := sub_pos.mpr (pow_lt_one₀ hε hε' hk.ne')
  exact ⟨div_nonneg (sub_nonneg.mpr hle) hp.le, (div_le_one₀ hp).mpr (by linarith)⟩

private theorem discard_law {q a : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (ha : a ≤ 1)
    (hle : q ≤ a) (d : ℝ) (hd : d = (a-q)/(1-q)) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ((ProbDist.bernoulli q h0 h1.le).prod (ProbDist.bernoulli d hd0 hd1)).map
      (fun b : Bool × Bool => b.1 || b.2) =
        ProbDist.bernoulli a (h0.trans hle) ha := by
  apply laws_eq
  intro b
  cases b <;> simp [ProbDist.map, Fintype.sum_prod_type, Fintype.sum_bool,
      ProbDist.prod, ProbDist.bernoulli, hd] <;>
    field_simp [(sub_pos.mpr h1).ne'] <;> ring

theorem virtual_erasures_iid {ε a : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) (ha : a ≤ 1)
    {k : ℕ} (hk : 0 < k) (hle : ε ^ k ≤ a) (n : ℕ) :
    let hd := discardRate_valid hε hε' ha hk hle
    let physical := Bridge.iidDist (ProbDist.bernoulli ε hε hε'.le) k
    let coin := ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2
    (Bridge.iidDist (physical.prod coin) n).map
        (fun z t => allErased (z t).1 || (z t).2) =
      Bridge.iidDist (ProbDist.bernoulli a ((pow_nonneg hε k).trans hle) ha) n := by
  dsimp only
  rw [iid_map _ n (fun z : (Fin k → Bool) × Bool => allErased z.1 || z.2)]
  congr 1
  have hd := discardRate_valid hε hε' ha hk hle
  have hq : ε ^ k < 1 := pow_lt_one₀ hε hε' hk.ne'
  let physical := Bridge.iidDist (ProbDist.bernoulli ε hε hε'.le) k
  let coin := ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2
  have hfactor :
      (physical.prod coin).map (fun z => allErased z.1 || z.2) =
        ((physical.map allErased).prod coin).map (fun z => z.1 || z.2) := by
    classical
    apply laws_eq
    intro b
    have factor {A : Type} [Fintype A] (P : ProbDist A) (f : A → Bool) :
        ((P.prod coin).map (fun z => f z.1 || z.2)).pmf b =
          ∑ c : Bool, ∑ x : A, P.pmf x * (if (f x || c) = b then coin.pmf c else 0) := by
      simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [factor physical (@allErased k), factor (physical.map allErased) (fun z => z)]
    apply Finset.sum_congr rfl
    intro c _
    exact Bridge.sum_pmf_mul_comp physical allErased
      (fun z => if (z || c) = b then coin.pmf c else 0)
  change (physical.prod coin).map _ = _
  rw [hfactor]
  rw [show physical.map allErased = _ from allErased_law hε hε'.le k]
  exact discard_law (pow_nonneg hε k) hq ha hle _ rfl hd.1 hd.2

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
