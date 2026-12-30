import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Prefix
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Extract

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Finset
variable {n k : ℕ}

theorem count_sum (u : Word n) : count u = ∑ i, if u i then 1 else 0 := by
  induction n with
  | zero => simp [count,survivors]
  | succ n ih =>
    obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) n 1).surjective u
    change count (Fin.append x y) = ∑ i, if Fin.append x y i then 1 else 0
    rw [count_append,Fin.sum_univ_add,ih]
    simp only [Fin.append_left,Fin.append_right]
    obtain ⟨b,rfl⟩ : ∃ b, bit b = y :=
      ⟨y 0, by funext i; rw [Subsingleton.elim i 0]; rfl⟩
    have h : count (bit b) = if b then 1 else 0 := by cases b <;> rfl
    rw [h]; cases b <;> simp [bit]

theorem count_card (u : Word n) : Fintype.card {i // u i = true} = count u := by
  rw [Fintype.card_subtype, count_sum]
  simp

theorem count_perm (u : Word n) (σ : Shuffle n) : count (u ∘ σ) = count u := by
  rw [count_sum,count_sum]
  exact Equiv.sum_comp σ (fun i => if u i then 1 else 0)

theorem same_count {u v : Word n} (h : count u = count v) :
    ∃ σ : Shuffle n, u = v ∘ σ := by
  have ht := (count_card u).trans (h.trans (count_card v).symm)
  have hc (b : Bool) : Fintype.card {i // u i = b} = Fintype.card {i // v i = b} := by
    cases b
    · have hu := Fintype.card_subtype_compl (fun i => u i = true)
      have hv := Fintype.card_subtype_compl (fun i => v i = true)
      simp only [Bool.not_eq_true,ht] at hu hv
      exact hu.trans hv.symm
    · exact ht
  let e := fun b => Fintype.equivOfCardEq (hc b)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

def canonical (n k : ℕ) : Word n := fun i => decide (i.val < k)

theorem canonical_count (hk : k ≤ n) : count (canonical n k) = k := by
  rw [← count_card,Fintype.card_subtype]
  simpa [initial,canonical] using initial_card hk

theorem mask_perm {q : ℝ} (hq : q ∈ Interior) (u : Word n) (σ : Shuffle n) :
    (masks hq n).pmf (u ∘ σ) = (masks hq n).pmf u := by
  unfold masks
  exact Equiv.prod_comp σ (fun i =>
    (InfoTheory.ProbDist.bernoulli q hq.1.le hq.2.le).pmf (u i))

theorem uniform_slice {q : ℝ} (hq : q ∈ Interior) (hk : k ≤ n) (f : Word n → ℝ) :
    ∑ u, (if count u = k then (masks hq n).pmf u else 0)*f u =
      (∑ u, if count u = k then (masks hq n).pmf u else 0) *
        mean (fun σ => f (canonical n k ∘ σ)) := by
  let p := fun u => if count u = k then (masks hq n).pmf u else 0
  have hi (σ : Shuffle n) :
      ∑ u, p u*f (u ∘ σ) = ∑ u, p u*f u := by
    let e : Word n ≃ Word n :=
      ⟨fun u => u ∘ σ, fun u => u ∘ σ.symm, by intro u; ext; simp, by intro u; ext; simp⟩
    have he := Equiv.sum_comp e (fun u => p u*f u)
    simpa only [e, Equiv.coe_fn_mk,p,count_perm,mask_perm] using he
  change ∑ u, p u*f u = (∑ u, p u)*_
  rw [← mean_const (n := n) (∑ u, p u*f u)]
  have he : mean (fun _ : Shuffle n => ∑ u, p u*f u) =
      mean (fun σ => ∑ u, p u*f (u ∘ σ)) := by simp_rw [hi]
  rw [he,mean_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [mean_mul]
  by_cases h : count u = k
  · obtain ⟨π,rfl⟩ := same_count (h.trans (canonical_count hk).symm)
    congr 1
    unfold mean
    exact congrArg (· / (Fintype.card (Shuffle n) : ℝ))
      (Equiv.sum_comp (Equiv.mulLeft π) (fun σ => f (canonical n k ∘ σ)))
  · simp [p,h]

noncomputable def sliceMass {q : ℝ} (hq : q ∈ Interior) (n k : ℕ) :=
  ∑ u, if count u = k then (masks hq n).pmf u else 0

theorem slice_positive {q : ℝ} (hq : q ∈ Interior) (hk : k ≤ n) :
    0 < sliceMass hq n k := by
  apply Finset.sum_pos'
  · intro u _
    split
    · exact (masks hq n).nonneg _
    · exact le_rfl
  refine ⟨canonical n k, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left (canonical_count hk)]
  simp only [masks,InfoTheory.Bridge.iidDist,InfoTheory.ProbDist.bernoulli]
  apply Finset.prod_pos
  intro i _
  split
  · exact hq.1
  · exact sub_pos.mpr hq.2

theorem conditional_expectation {q : ℝ} (hq : q ∈ Interior) (hk : k ≤ n) (f : Word n → ℝ) :
    (∑ u, (if count u = k then (masks hq n).pmf u else 0)*f u) / sliceMass hq n k =
      mean (fun σ => f (canonical n k ∘ σ)) := by
  rw [uniform_slice hq hk f,div_eq_iff (slice_positive hq hk).ne',mul_comm]
  rfl

run_cmd do
  for result in #[``count_sum, ``count_card, ``count_perm, ``same_count, ``canonical_count,
      ``mask_perm, ``uniform_slice, ``slice_positive, ``conditional_expectation] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
